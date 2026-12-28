# Recovering a Relativistic Star from Its Tidal Love Numbers

Jan Vorel · Paper 5 · 27 December 2026

[Interactive guide](https://evolvion.github.io/Stellar-Reconstruction/) · [Annotated paper](https://evolvion.github.io/Stellar-Reconstruction/letter.html) · [Lean explorer](https://evolvion.github.io/Stellar-Reconstruction/lean.html) · [Paper PDF](Stellar-Reconstruction.pdf) · [LaTeX source](paper/Paper-5.tex) · [References](paper/refs.bib) · [Lean proofs and scope](lean/README.md)

For a spherical perfect fluid of known mass, Theorem 1 asks how much of a single star can be recovered from its exact static electric responses. The even multipoles alone suffice under the stated assumptions. The result concerns infinite, exact data. It gives no stability estimate for finite or noisy measurements.

The proof has two steps. Sections II–IV identify a positive string density from the tidal data. Section V recovers the geometry from that density by solving one linear equation and taking quadratures. Sections VI–VIII treat the black-hole comparison, the radius and the leading surface coefficient.

## Interactive guide

Open the [online guide](https://evolvion.github.io/Stellar-Reconstruction/) or open `index.html` in a browser with the repository files together. All three pages work offline.

- [Reconstruct a uniform star](https://evolvion.github.io/Stellar-Reconstruction/#simulator). Choose a radius and a shell, then compare the recovered pressure, mass and lapse with the exact solution. The example starts with the known string. The [radius experiment](https://evolvion.github.io/Stellar-Reconstruction/#radius-law) separately uses the four finite degrees in Table I.
- [Read the annotated paper](https://evolvion.github.io/Stellar-Reconstruction/letter.html). Select an equation or passage for an explanation and related Lean source. Notes stay in browser storage when available and can be exported as Markdown.
- [Explore the Lean proofs](https://evolvion.github.io/Stellar-Reconstruction/lean.html). Search by module or declaration, inspect the assumptions and follow the imports. The page displays source code. Run Lean locally to verify it.

## What Lean verifies

The [main Lean proofs](lean/StellarReconstruction/SingleStar.lean) cover uniqueness and linear reconstruction from flat-space Love ratios or AdS boundary slopes. Starting from the stellar phase equations, equilibrium jumps, regular center data and exterior modes, Lean proves that the discrete measurements determine the full response, the string density and the physical fields through the center, including existing one-sided density traces.

**The inverse step is proved for bounded stellar matter.** The manuscript invokes the classical string correspondence. Lean gives a separate proof using a complex transfer determinant at equal optical depth. This proof allows density jumps and oscillatory differences between the stars. A second result for right-analytic string densities permits any unbounded family of multipoles.

The [verification guide](lean/README.md) lists the precise hypotheses, results on the horizon branch, radius and surface laws, and commands for recompilation and kernel replay. The field equations, existence of physical stellar and normalized Legendre modes, and mass differentiability in the black-hole comparison remain inputs.

## Build the paper

Run `python3 build.py` from this directory with Python 3 and Tectonic installed. Use `python3 build.py --offline` when the TeX resources are cached. The script runs TeX and BibTeX in a temporary directory, checks the logs and writes `Stellar-Reconstruction.pdf`.

The manuscript uses the two-column Physical Review D layout in REVTeX 4.2. The paper and the [Lean project](lean/) build independently.

To regenerate `letter.html` and `lean.html` along with the PDF, install Pandoc with MathML support and run `python3 build.py --guide`. Add `--offline` to use cached TeX resources. The generator uses the manuscript’s LaTeX labels, [reading notes](guide/reader-notes.txt) and local Lean sources. The simulator lives in `index.html`, `guide/main.js` and `guide/main.css`.
