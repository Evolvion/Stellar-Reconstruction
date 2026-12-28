#!/usr/bin/env python3
"""Build the two-column manuscript and optionally regenerate its offline guides."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PDF = ROOT / "Stellar-Reconstruction.pdf"
PROBLEM = re.compile(
    r"Overfull \\[hv]box|Missing character|undefined references|(?:Citation|Reference) .+ undefined"
    r"|multiply defined|float is stuck|Deferred float stuck|Warning--",
    re.IGNORECASE,
)


def build(offline, guide=False):
    with TemporaryDirectory(prefix="stellar-paper-") as tmp:
        work = Path(tmp)
        for name in ("Paper-5.tex", "refs.bib"):
            shutil.copyfile(ROOT / "paper" / name, work / name)
        opts = ["--only-cached"] if offline else []
        subprocess.run(
            ["tectonic", *opts, "--untrusted", "--keep-logs", "--keep-intermediates", "Paper-5.tex"],
            cwd=work, env=dict(os.environ, SOURCE_DATE_EPOCH="1798329600"), check=True,
        )
        problems = [
            line for ext in ("log", "blg")
            for line in (work / f"Paper-5.{ext}").read_text(errors="replace").splitlines()
            if PROBLEM.search(line)
        ]
        if problems:
            raise RuntimeError("\n".join(problems))
        if guide:
            subprocess.run(
                [sys.executable, "-B", ROOT / "guide" / "generate.py", work / "Paper-5.aux"],
                check=True,
            )
        shutil.copyfile(work / "Paper-5.pdf", PDF)
    print(f"Built {PDF.name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="use only cached Tectonic resources")
    parser.add_argument("--guide", action="store_true", help="rebuild the HTML reader and Lean explorer with Pandoc")
    options = parser.parse_args()
    build(options.offline, options.guide)
