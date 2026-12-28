"""Generate the annotated article and proof explorer using the manuscript build labels."""
import sys
from hashlib import sha256
from html import escape as esc
import json
from pathlib import Path
import re
import subprocess as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PAPER = ROOT / "paper"
TEX = (PAPER / "Paper-5.tex").read_text()
BIB = (PAPER / "refs.bib").read_text()
TITLE = re.search(r"\\title\{(.*?)\}", TEX)[1]
NAME = re.search(r"\\author\{(.*?)\}", TEX)[1]
EMAIL = re.search(r"\\email\{(.*?)\}", TEX)[1]
DATE = re.search(r"\\date\{(.*?)\}", TEX)[1]
LABEL = r"\\label\{([^}]+)\}"


def require(test, note):
    if not test:
        raise ValueError(note)


def pandoc(content, source, target, *opts):
    job = sp.run(["pandoc", "-f", source, "-t", target, "--wrap=none", *opts],
                 input=content, capture_output=True, text=True, encoding="utf-8")
    require(not job.returncode and not job.stderr.strip(), job.stderr[:1500])
    return job.stdout


def header(page, title, stylesheet="reader"):
    base = (ROOT / "index.html").read_text()
    mast = re.search(r'<a class="tg-skip".*?</header>', base, re.S)[0]
    mast = mast.replace(f'href="{page}.html"', f'href="{page}.html" aria-current="page"')
    return f"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light"><meta name="author" content="{esc(NAME)}">
<meta name="referrer" content="no-referrer">
<title>{esc(title)} · {esc(NAME)}</title>
<link rel="stylesheet" href="guide/main.css"><link rel="stylesheet" href="guide/{stylesheet}.css">
<script defer src="guide/{stylesheet}.js"></script>
</head><body class="reading">{mast}
"""


NOTES = {}
for row in (HERE/"reader-notes.txt").read_text().splitlines():
    if row and not row.startswith("#"):
        key, title, note, target = row.split("|")
        require(key not in NOTES, "Duplicate annotation "+key)
        NOTES[key] = (title, note, target)

FOLLOW = {
    "abstract": "thm-main", "thm-main": "eq-muntz", "eq-muntz": "lem-discrete",
    "lem-discrete": "eq-depth", "eq-depth": "eq-duhamel", "eq-duhamel": "eq-recover",
    "eq-recover": "eq-read", "eq-read": "eq-kink", "thm-order": "lem-signs",
    "prop-laplace": "cor-power", "cor-power": "thm-ads", "thm-ads": "thm-flat",
    "thm-flat": "tab-check", "eq-flatradius": "tab-check",
}
DEMO = {key: "simulator" for key in ("eq-main", "eq-duhamel", "eq-recover", "eq-read")}
DEMO.update({key: "radius-law" for key in ("thm-flat", "eq-flatradius", "tab-check")})


def references(cited):
    records = {row["id"]: row for row in json.loads(pandoc(BIB, "biblatex", "csljson"))}
    require(set(records) == set(cited), "Uncited or missing reference")
    out = []
    for key, n in sorted(cited.items(), key=lambda p: p[1]):
        rec = records[key]
        authors = []
        for author in rec["author"]:
            name = author.get("literal") or " ".join(
                author.get(k, "") for k in ("given", "family")).strip()
            authors.append(name)
        author = ", ".join(authors).replace(", others", " et al.")
        journal = " ".join(str(x) for x in (rec.get("container-title"), rec.get("volume"),
                         rec.get("page", "").replace("-", "–")) if x)
        if key in ("Gravity", "Bounds", "DLMF"):
            bibentry = next(line for line in BIB.splitlines() if line.startswith("@misc{"+key+","))
            url = re.search(r"\\href\{(https://[^}]+)\}", bibentry)[1]
            journal = "Section 14.8" if key == "DLMF" else "Zenodo preprint "+url.split(".")[-1]
        else:
            url = "https://doi.org/"+rec["DOI"] if "DOI" in rec else rec["URL"]
        year = rec["issued"]["date-parts"][0][0]
        extra = (' · <a href="https://doi.org/10.1088/0004-637X/697/1/964">2009 erratum</a>'
                 if key == "Hinderer" else "")
        if key == "DLMF":
            extra = (', <a href="https://dlmf.nist.gov/14.15">14.15(iii)</a>'
                     ' and <a href="https://dlmf.nist.gov/10.40">10.40</a>')
        title = esc(rec["title"])
        out.append(f'<li id="ref-{n}">{esc(author)} ({year}). '
                   f'<a href="{esc(url)}">{title}</a>. {esc(journal)}{extra}</li>')
    return '<section id="references"><h2>References</h2><ol>'+"\n".join(out)+'</ol></section>'


def anchor(label):
    return label.replace(":", "-")


class Renderer:
    def __init__(self, aux):
        self.labels = {key: (number.replace(r"\,", " "), page)
                       for key, number, page in re.findall(
                           r"\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{(\d+)\}", aux)}
        self.cited = {k:int(n) for k,n in re.findall(r"\\bibcite\{([^}]+)\}\{\{(\d+)\}", aux)}
        self.units, self.links, self.toc, self.menu, self.data = [], [], [], [], {}
        self.used = set()
        self.section = self.topic = "abstract"
        self.heading = "Abstract"
        self.number = "Summary"
        self.eqs = self.sub = self.par = 0

    def protect(self, link):
        self.links.append(link)
        return f"ZZLINK{len(self.links)-1}ZZ"

    def cite(self, m):
        out = []
        for item in m[1].split(","):
            n = self.cited[item]
            out.append(f'<a href="#ref-{n}" aria-label="Reference {n}">{n}</a>')
        return self.protect('<span class="citation">['+", ".join(out)+']</span>')

    def unit(self, source):
        def link(m):
            name = m[1]
            return self.protect(f'<a href="#{anchor(name)}">{esc(self.labels[name][0])}</a>')
        source = re.sub(LABEL, "", source)
        source = source.replace(r"\nonumber", "")
        source = re.sub(r"\\eqref\{([^}]+)\}", r"(\\ref{\1})", source)
        source = re.sub(r"\\ref\{([^}]+)\}", link, source)
        source = re.sub(r"\\cite\{([^}]+)\}", self.cite, source)
        source = re.sub(r"\\rm ([a-zA-Z]+)", r"\\mathrm{\1}", source)
        if r"\texttt{lean/}" in source:
            source = source.replace(r"\texttt{lean/}", self.protect(
                '<a href="lean/README.md"><code>lean/</code></a>'))
        self.units.append(source.strip())
        return f"ZZUNIT{len(self.units)-1}ZZ"

    def mathml(self, doc):
        definitions = "\n".join(line for line in TEX.splitlines()
                                if line.startswith(r"\newcommand") and r"\claimname" not in line)
        definitions += r"\newcommand{\arcosh}{\operatorname{arcosh}}"
        definitions = re.sub(r"\\rm ([a-zA-Z]+)", r"\\mathrm{\1}", definitions)
        marker = "ZZFIELDBREAKZZ"
        tex = definitions+"\n\\begin{document}\n"+("\n\n"+marker+"\n\n").join(self.units)
        output = pandoc(tex+"\n\\end{document}", "latex", "html5", "--math-method=mathml")
        parts = output.strip().split(f"<p>{marker}</p>")
        require(len(parts)==len(self.units), "A field was lost during typesetting")
        cooked = []
        for part, raw in zip(parts, self.units):
            txt = part.strip()
            require(txt.startswith("<p>") and txt.endswith("</p>") and txt.count("<p>")==1,
                    f"Unexpected layout in {raw[:65]} / {txt[:140]}")
            require(txt.count('<math display="inline"') == raw.count("$")//2, "Inline math "+raw[:85])
            require('class="math ' not in txt and "data-reference=" not in txt, "Unconverted "+raw)
            txt = txt[3:-4].replace("<mtable>", '<mtable displaystyle="true">')
            txt = re.sub(r"ZZLINK(\d+)ZZ",lambda m:self.links[int(m[1])],txt)
            cooked.append(txt)
        return re.sub(r"ZZUNIT(\d+)ZZ", lambda m:cooked[int(m[1])], doc)

    def table(self, src):
        raw = src.split(r"\begin{tabular}", 1)[1].split("\n",1)[1].split(r"\end{tabular}")[0]
        raw = re.sub(r"\\(?:toprule|bottomrule|midrule)", "", raw)
        rows = [r.strip().split("&") for r in raw.split(r"\\") if r.strip()]
        columns = len(rows[0])
        items = []
        for i,row in enumerate(rows):
            if len(row) == 1:
                items.append(f'<tr class="subline"><td colspan="{columns}">{self.unit(row[0])}</td></tr>')
            else:
                require(len(row)==columns, "Table entry "+str(row))
                cells = [f'<th scope="col">{self.unit(t)}</th>' if not i else
                         f'<td>{self.unit(t)}</td>' for t in row]
                items.append("<tr>"+"".join(cells)+"</tr>")
        return ('<div class="table" tabindex="0"><table><thead>'+items[0]+'</thead><tbody>'
                +"".join(items[1:])+'</tbody></table></div>')

    def new_section(self, text):
        title = re.sub(LABEL, "", text).strip().split("{",1)[1][:-1]
        label = re.search(LABEL,text)
        if text.startswith(r"\section"):
            self.section = self.topic = anchor(label[1])
            n = self.labels[label[1]][0]
            self.number = "Section "+n
            self.sub = 0
            self.toc.append((self.section,n,NOTES[self.section][0]))
            self.menu.append((self.section, self.number+" · "+title))
            self.heading = title
            return (f'<h2 id="{self.section}"><span>{self.number}</span>{esc(title)}</h2>')
        self.sub += 1
        self.topic = anchor(label[1]) if label else self.section
        self.heading = title
        slug = self.topic if label else f"{self.section}-sub{self.sub}"
        self.menu.append((slug,"　"+title))
        return f'<h3 id="{slug}">{esc(title)}</h3>'

    def passage(self, src):
        label = re.search(LABEL,src)
        which = anchor(label[1]) if label else None
        page = self.labels[label[1]][1] if label else None
        category = "prose"
        if src.startswith(r"\begin{table}"):
            loc = "Table "+self.labels[label[1]][0]
            caption = re.search(r"\\caption\{(.*)\}\s*\\label", src, re.S)[1]
            content = (self.table(src)+f'<p><strong>{loc}.</strong> {self.unit(caption)}</p>')
            self.menu.append((which, "　"+loc))
        elif src.startswith((r"\begin{equation}", r"\begin{align", r"\[")):
            number = self.labels[label[1]][0] if label else ""
            require(not (src.startswith((r"\begin{equation}", r"\begin{align}")) and not number),
                    "Missing equation label")
            self.eqs += bool(number)
            loc = f"Equation ({number})" if number else "Formula · "+self.heading
            counter = f'<span class="num">({number})</span>' if number else ""
            content = (f'<div class="formula"><div class="display" tabindex="0" role="group" '
                       f'aria-label="{esc(loc)}">{self.unit(src)}</div>{counter}</div>')
            category = "equation"
        else:
            claim = re.match(r"\\begin\{(theorem|lemma|prop|cor)\}\[([^\]]+)\]", src)
            if claim:
                kind = {"theorem":"Theorem", "lemma":"Lemma", "prop":"Proposition", "cor":"Corollary"}
                loc = kind[claim[1]]+" "+self.labels[label[1]][0]
                src = r"\emph{"+loc+" ("+claim[2]+").} "+src[claim.end():]
                category = "claim"
                self.menu.append((which, "　"+loc+" · "+NOTES[which][0]))
            elif self.section=="abstract":
                which = "abstract"
                category = "summary"
                loc, page = "Abstract", "1"
            else:
                self.par+=1
                loc = self.number+" · Passage "+str(self.par)
            content = "<p>"+self.unit(src)+"</p>"
        if not which:
            which = "p-"+sha256((self.section+" "+" ".join(src.split())).encode()).hexdigest()[:12]
            if which in self.data:
                which += "-"+str(len(self.data))
        require(which not in self.data,"Duplicate anchor "+which)
        key = which if which in NOTES else self.topic
        title, note, target = NOTES[key]
        self.used.add(key)
        module, _, decl = target.partition(".")
        direct = [LOOKUP[module][decl][1], decl] if decl else None
        require(module == "-" or module in LOOKUP, "Unknown Lean module "+module)
        follow = FOLLOW.get(which)
        self.data[which] = dict(id=which, label=loc, topic=self.heading, title=title, note=note,
                                section=self.section, module=None if module=="-" else module,
                                direct=direct, next=[follow, NOTES[follow][0]] if follow else None,
                                demo=DEMO.get(which), page=page)
        return (f'<div id="{which}" class="passage {category}"><button type="button" class="annotate" '
                f'aria-label="Review {esc(loc)}" title="Explain or annotate"><svg width="20" height="20" '
                f'aria-hidden="true"><use href="#bubble"/></svg></button>{content}</div>')

    def body(self):
        abstract = TEX.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0].strip()
        paper = TEX.split(r"\maketitle")[1].split(r"\bibliographystyle")[0]
        paper = paper.replace(r"\newpage", "").replace(r"\interlinepenalty=10000", "")
        paper = re.sub(r"\\end\{(?:theorem|lemma|prop|cor|argument)\}", "\n\n", paper)
        paper = re.sub(r"\\begin\{argument\}(?:\[([^\]]+)\])?",
                       lambda m: "\n\n"+r"\emph{"+(m[1] or "Proof")+".} ", paper)
        # Each numbered row gets a separate link, retaining its continuation lines.
        paper = re.sub(r"(\\label\{eq:[^}]+\})\\\\", r"\1\\end{align}\n\\begin{align}", paper)
        chunks = [self.passage(abstract)]
        tokens = (r"\\(?:section|subsection)\{[^\n]*\}(?:\s*\\label\{[^}]+\})?"
                  r"|\\begin\{(equation|align|table)\}.*?\\end\{\1\}|\\\[.*?\\\]")
        def prose(raw):
            for par in re.split(r"\n\s*\n", raw.strip()):
                if par.strip():
                    chunks.append(self.passage(par.strip()))
        end = 0
        for match in re.finditer(tokens,paper,re.S):
            prose(paper[end:match.start()])
            text = match[0]
            if text.startswith((r"\section", r"\subsection")):
                chunks.append(self.new_section(text))
            else:
                chunks.append(self.passage(text))
            end = match.end()
        prose(paper[end:])
        require(set(NOTES)-self.used <= {s for s,_,_ in self.toc}, "Missing notes "+str(set(NOTES)-self.used))
        require({anchor(k) for k in self.labels if k.startswith("eq:")} <= self.data.keys(),
                "Missing equation anchors")
        require(self.eqs==len([k for k in self.labels if k.startswith("eq:")]), "Lost equation")
        return self.mathml("\n".join(chunks))+"\n"+references(self.cited)


def render(aux):
    reader = Renderer(aux)
    body = reader.body()
    toc = '<a href="#abstract">Abstract</a>'+''.join(
        f'<a href="#{tag}"><span>{num}</span>{esc(txt)}</a>' for tag,num,txt in reader.toc)
    toc += '<a href="#references">References</a>'
    menu = ''.join(f'<option value="{key}">{esc(title)}</option>' for key,title in reader.menu)
    template = (HERE/"reader.template").read_text()
    values = {"HEADER":header("letter",TITLE), "BODY":body, "TITLE":esc(TITLE),
              "NAME":esc(NAME), "DATE":esc(DATE), "EMAIL":esc(EMAIL),
              "TOC":toc, "MENU":menu, "COUNT":str(reader.eqs),
              "MAP": json.dumps(reader.data, ensure_ascii=False, separators=(",",":")).replace("<",r"\u003c")}
    for key, thing in values.items():
        template = template.replace("@@"+key+"@@",thing)
    ids = re.findall(r' id="([^"]+)"', template)
    require(len(ids)==len(set(ids)), "Repeated ID")
    for href in re.findall(r'href="(#[^"]+)"', template):
        require(href[1:] in ids, "Unresolved internal link "+href)
    for item in reader.data.values():
        if item["next"]:
            require(item["next"][0] in ids, "Missing follow-up for "+item["id"])
    for k in ("ZZLINK","ZZUNIT","@@",r"\eqref",r"\nonumber","<merror"):
        require(k not in template, "Unresolved typesetting "+k)
    print(f"HTML paper: {len(reader.data)} passages, {reader.eqs} equations, {len(reader.cited)} references.")
    return template


LEAN = ROOT / "lean"
SRC = LEAN / "StellarReconstruction"
LOOKUP = {}
# Modules are arranged by their primary use in the argument.
GROUPS = {
    "thm-main": "SingleStar PhysicalRecovery TheoremOne",
    "sec-reduction": "Geometry Background String TidalMode",
    "sec-transfer": "FlatData AdSData",
    "lem-discrete": "Uniqueness Inverse TransferEnergy InverseContinuum InverseColumns TransferSeries "
                    "IntegralInverse InitialInterval",
    "sec-string": "Principal Growing Volterra WeylSolution Energy Pick Interpolate Direct "
                  "Spectral Sampling Bernstein Cayley Blaschke DiskFactor Schur",
    "sec-recovery": "Depth DepthChart Reconstruction Duhamel Areal",
    "thm-order": "TheoremTwo ExteriorOrder Comparison Matching VacuumSlope Horizon HorizonBranch",
    "prop-laplace": "Fluid FluidBounds FluidLayer Layer LayerState LayerSource LayerExponent "
                    "LayerIdentity LayerLaplace SlopeBound Surface",
    "sec-radius": "Radii RadiusLaws AdSTransport FlatMatching Legendre ModeEndpoints",
    "sec-close": "Attenuation",
}
MODULE = {name: key for key, names in GROUPS.items() for name in names.split()}


DECL = re.compile(r"^(?:(?:noncomputable|protected|private|partial|unsafe) )*(theorem|lemma|structure|abbrev|def)\s+([^\s(:{]+)")
KEY = re.compile(r"\b(import|theorem|lemma|abbrev|def|structure|namespace|variable|noncomputable|open|end|where|by|have|let|obtain|show|from|apply|exact|if|then|else|calc|fun|intro|at|using|with|in|do|private)\b")


def highlight(line, comment):
    if comment or line.lstrip().startswith("/-"):
        return '<em>'+esc(line)+'</em>', "-/" not in line
    code, sep, body = line.partition("--")
    tokens = KEY.sub(r'<b>\1</b>', esc(code))
    return tokens + (f"<em>{esc(sep+body)}</em>" if sep else ""), False


def unit(name, n):
    anchor = MODULE[name]
    title = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", name.replace("AdS", "Ads")).replace("Ads ", "AdS ")
    source = (SRC / f"{name}.lean").read_text()
    doc = re.search(r"/-!(.*?)-/", source, re.S)
    lead = " ".join(doc[1].strip().lstrip("# ").split()) if doc else NOTES[anchor][1]
    imports = re.findall(r"^import StellarReconstruction\.(\w+)", source, re.M)
    refs = " ".join(f'<a href="#{ref}">{ref}</a>' for ref in imports)
    if refs:
        refs = '<span class="edges">Imports '+refs+'</span>'
    lines, declarations = [], {}
    comment = False
    for i, raw in enumerate(source.splitlines(), 1):
        m = None if comment else DECL.match(raw)
        target = f"{name}-L{i}"
        if m:
            require(m[2] not in declarations, "Ambiguous declaration "+name+"."+m[2])
            declarations[m[2]] = (m[1],target)
        code, comment = highlight(raw, comment)
        lines.append(f'<span class="line" id="{target}"><a tabindex="-1" aria-label="Line {i}" href="#{target}">{i}</a><span>{code}</span></span>')
    if not declarations:
        raise ValueError(f"No declarations in {name}")
    options = "".join(f'<option value="{target}">{esc(key)}</option>'
                      for key,(_,target) in declarations.items())
    block = f"""<details class="module" id="{name}">
<summary><span class="num">{n:02d}</span><div><h3>{esc(title)}</h3><span>{name}.lean</span></div><i aria-hidden="true"></i></summary>
<div class="inside">
<p>{esc(lead)}</p>
<div class="source-links"><a href="letter.html#{anchor}">Read in the paper ↗</a>
<a href="lean/StellarReconstruction/{name}.lean">Source file</a>{refs}</div>
<div class="code-tools"><select aria-label="Find a declaration in {name}"><option value="">Go to a declaration…</option>{options}</select>
<button class="copy" type="button">Copy source</button></div>
<pre tabindex="0" aria-label="{name} source"><code>{"".join(lines)}</code></pre>
</div></details>"""
    return block, declarations


def build():
    files = {f.stem for f in SRC.glob("*.lean")}
    if files != set(MODULE):
        raise ValueError(f"Unmatched modules {files.symmetric_difference(MODULE)}")
    blocks, lookup = [], LOOKUP
    for n, name in enumerate(MODULE, 1):
        block, declarations = unit(name,n)
        blocks.append(block)
        lookup[name] = declarations

    def link(module, decl, title=None):
        target = lookup[module][decl][1]
        return f'<a href="#{target}">{esc(title or decl)}</a>'

    statements = len(re.findall(r"^#print axioms ",(LEAN/"Audit.lean").read_text(),re.M))
    version = (LEAN/"lean-toolchain").read_text().strip().split(":v")[-1]
    result = header("lean","Lean proof explorer","explorer") + f"""
<main id="content" class="explorer" tabindex="-1">
<section class="hero">
<div><p class="eyebrow">Proof explorer · Lean {esc(version)}</p>
<h1>What did Lean <em>check?</em></h1></div>
<p>Follow the argument from the observed tides to the recovered fields. Search the sources below or <a href="#replay">repeat the check</a> locally.</p>
</section>
<section class="example" aria-labelledby="example-title">
<div class="formula-block">
<p class="eyebrow">Theorem 1 · Single-star uniqueness</p>
<h2 id="example-title">From tides to geometry</h2>
<div class="bound" aria-label="B double prime minus B equals twice the square root of f at xi of t"><math><msup><mi>B</mi><mo>″</mo></msup><mo>−</mo><mi>B</mi><mo>=</mo><mn>2</mn><msqrt><mi>f</mi><mo>(</mo><mi>ξ</mi><mo>(</mo><mi>t</mi><mo>)</mo><mo>)</mo></msqrt></math></div>
<a href="letter.html#eq-duhamel">See the integral solution in Eq. (26) →</a>
</div>
<ol>
<li><h3>Start with the observations</h3><p>Read {link("SingleStar","flat_modes")} for Love ratios and {link("SingleStar","ads")} for boundary slopes in anti-de Sitter space. Both statements list the inputs needed for uniqueness.</p></li>
<li><h3>Identify the string</h3><p>{link("Uniqueness","samples_to_response")} recovers the full response from exact samples. Under the stellar energy bound, {link("TransferEnergy","inverse")} identifies the string density.</p></li>
<li><h3>Recover the fields</h3><p>{link("Duhamel","explicit_formula")} solves the linear equation. Follow {link("SingleStar","reconstruct")} to compare the two stars at the same physical radius.</p></li>
</ol>
</section>
<section class="scope" aria-label="Limits of verification">
<div><h2>Which proof does Lean use?</h2>
<p>The <a href="letter.html#lem-discrete">paper</a> invokes the classical string correspondence. Lean gives a direct argument using a determinant of transfer solutions at equal optical depth. Inspect <a href="#InverseContinuum">the analytic step</a>.</p></div>
<div><h2>What remains an input?</h2>
<p>The field equations, existence of physical stellar and normalized Legendre modes, and mass differentiability in the comparison are assumptions. The <a href="index.html#simulator">numerical illustration</a> runs separately in the browser. <a href="lean/README.md">Full verification scope →</a></p></div>
</section>
<section class="catalogue" id="modules" aria-labelledby="modules-title">
<div class="library-title"><div><p class="eyebrow">{len(blocks)} modules · {statements} audited results</p><h2 id="modules-title">Inspect the proof</h2></div>
<div class="search"><label for="query">Search files, definitions and theorems</label>
<input id="query" type="search" autocapitalize="off" autocomplete="off" spellcheck="false" placeholder="Try “inverse” or “flat_modes”"></div></div>
<p role="status" id="result" hidden></p>
<div id="matches" hidden></div>
<div id="modules-list">{"".join(blocks)}</div>
</section>
<section id="replay">
<div><p class="eyebrow">Reproduce the check</p><h2>Run Lean locally</h2>
<p>From the project directory, use the pinned toolchain and Lake manifest. The first run downloads dependencies. With a matching mathlib cache, the <a href="lean/README.md">offline instructions</a> describe a separate replay.</p></div>
<div><pre tabindex="0"><code id="commands">cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v StellarReconstruction</code></pre>
<div class="code-tools"><a href="lean/Audit.lean">Axiom audit</a><a href="lean/StellarReconstruction.lean">All imports</a><button type="button" class="copy">Copy commands</button></div></div>
</section>
<footer><a href="index.html">Reconstruct a star</a><a href="letter.html">Read the paper</a><a href="#content">Back to top ↑</a></footer>
</main><div role="status" class="toast" id="copy-status" hidden></div></body></html>"""

    print(f"Lean source explorer: {len(blocks)} modules, {statements} public theorems.")

    return result+"\n"


if __name__ == "__main__":
    explorer = build()
    article = render(Path(sys.argv[1]).read_text())
    (ROOT/"lean.html").write_text(explorer)
    (ROOT/"letter.html").write_text(article)
