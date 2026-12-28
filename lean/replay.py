#!/usr/bin/env python3
"""Check all local proofs offline using Lean and a trusted mathlib LTR3 cache."""

from argparse import ArgumentParser
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PROJECT = "StellarReconstruction"
PIN = (ROOT / "lean-toolchain").read_text().strip()
ELAN_NAME = PIN.replace("/", "--").replace(":", "---")
ELAN_HOME = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
CACHE_HOME = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def project():
    """Enumerate local imports and check that Audit.lean covers all public theorems."""
    graph, direct, theorems = {}, set(), set()
    for path in [ROOT / f"{PROJECT}.lean", *sorted((ROOT / PROJECT).glob("*.lean"))]:
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        source = path.read_text()
        imports = re.findall(r"^import (\S+)", source, re.M)
        graph[name] = [m for m in imports if m.startswith(PROJECT + ".")]
        direct.update(m for m in imports if m.startswith("Mathlib."))
        ns = re.search(r"^namespace (\S+)", source, re.M)
        if ns:
            theorems.update(ns[1] + "." + t for t in
                            re.findall(r"^(?:theorem|lemma) (\S+)", source, re.M))
        if re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", source):
            raise ValueError(f"Unexpected proof shortcut or axiom in {path.name}")
    audited = set(re.findall(r"^#print axioms (\S+)", (ROOT / "Audit.lean").read_text(), re.M))
    if audited != theorems or not audited:
        raise ValueError(f"Audit.lean mismatch: {sorted(audited ^ theorems)}")
    return TopologicalSorter(graph).static_order(), direct, audited


def index_cache(cache):
    """The first path in each LTR3 archive names a Lake module trace."""
    entries = {}
    for archive in sorted(cache.glob("*.ltar")):
        with archive.open("rb") as f:
            header = f.read(1024)
        if not header.startswith(b"LTR3"):
            continue
        entry = header[12:].split(b"\0", 1)[0].decode("utf-8")
        if not entry.endswith(".trace") or "build/lib/lean/" not in entry:
            continue
        obj = Path(entry).with_suffix(".olean")
        if obj.is_absolute() or ".." in obj.parts:
            raise ValueError(f"Invalid cached path in {archive.name}")
        module = entry.split("build/lib/lean/")[-1][:-6].replace("/", ".")
        if module in entries:
            entries[module] = None  # reject ambiguous versions if needed
        else:
            entries[module] = (archive, obj)
    return entries


def dependencies(tools, cache, work, direct):
    index = index_cache(cache)
    pending, done = set(direct), set()
    with subprocess.Popen([tools / "lean", "--run", ROOT / "Imports.lean"], cwd=work,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as reader:
        while pending:
            batch = sorted(pending)
            missing = [m for m in batch if not index.get(m)]
            if missing:
                raise RuntimeError(f"Missing or ambiguous cached modules: {missing[:5]}")
            done.update(batch)
            pending.clear()
            files = [index[m] for m in batch]
            subprocess.run([tools / "leantar", "--jobs", "2", "-x", "-"], cwd=work,
                           input="".join(f"{p}\n" for p, _ in files), text=True, check=True)
            for _, obj in files:
                reader.stdin.write(f"{obj}\n")
                reader.stdin.flush()
                line = reader.stdout.readline()
                if not line:
                    raise RuntimeError(f"Cannot read Lean imports of {obj}")
                pending.update(m for m in line.split() if m in index and m not in done)
        reader.stdin.close()
    if reader.returncode:
        raise RuntimeError("Lean failed to read cache metadata")
    print(f"Extracted {len(done)} cached dependencies", flush=True)
    return [work, work / ".lake/build/lib/lean",
            *sorted(work.glob(".lake/packages/*/.lake/build/lib/lean"))]


def check(tools, work, roots, order, audited):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS="2",
               PATH=str(tools) + os.pathsep + os.environ.get("PATH", ""))
    lean = [tools / "lean", "-j2", "-DwarningAsError=true", "-R", ROOT]
    for module in order:
        path = Path(*module.split("."))
        obj = (work / path).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        print(f"Checking {module}", flush=True)
        subprocess.run([*lean, "-o", obj, (ROOT / path).with_suffix(".lean")], cwd=work,
                       env=env, check=True)
    output = subprocess.check_output([*lean, ROOT / "Audit.lean"], cwd=work,
                                     env=env, text=True)
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    found = {n for n, _ in records}
    if found != audited:
        raise ValueError(f"Unexpected axiom output: {sorted(found ^ audited)}\n{output}")
    used = {a.strip() for _, deps in records for a in deps.split(",") if a.strip()}
    if not used <= STANDARD:
        raise ValueError(f"Nonstandard axioms: {sorted(used - STANDARD)}")
    print(f"Audited {len(found)} theorems. Axioms: {', '.join(sorted(used))}", flush=True)
    subprocess.run([tools / "leanchecker", "-v", PROJECT], cwd=work, env=env, check=True)
    print("All local modules replayed with the Lean kernel.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, default=ELAN_HOME / "toolchains" / ELAN_NAME,
                        help="location of the pinned Lean installation")
    parser.add_argument("--cache", type=Path, default=CACHE_HOME / "mathlib",
                        help="trusted local directory of mathlib .ltar files")
    args = parser.parse_args()
    tools = args.prefix.expanduser().resolve() / "bin"
    version = subprocess.check_output([tools / "lean", "--version"], text=True).strip()
    if "version " + PIN.split(":v")[1] + "," not in version:
        raise RuntimeError(f"Expected {PIN}, found {version}")
    print(version, flush=True)
    order, direct, audited = project()
    with TemporaryDirectory(prefix="stellar-reconstruction-lean-") as directory:
        work = Path(directory).resolve()
        roots = dependencies(tools, args.cache.expanduser().resolve(), work, direct)
        check(tools, work, roots, order, audited)


if __name__ == "__main__":
    main()
