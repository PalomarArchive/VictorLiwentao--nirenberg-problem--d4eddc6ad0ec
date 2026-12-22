# A spectral criterion for prescribed Gauss curvature on the two-sphere

**Wentao Li and ChatGPT (OpenAI)** · Research draft · December 12, 2026

[Paper (10 pages)](nirenberg.pdf) · [Main theorem in Lean](ProofAtlas/Nirenberg/Original.lean#L33) · [Paper-to-Lean guide](docs/259.md) · [LaTeX](paper.tex) · [BibTeX](citation.bib)

Which smooth functions $K$ on the unit sphere arise as the Gauss curvature of a metric $e^{2u}g_{\mathrm{round}}$ for some smooth real function $u$? This is the **Nirenberg problem** in fixed coordinates.

Theorem 1.1 gives a spectral criterion. At each level, form a finite symmetric matrix from the spherical harmonic coefficients of $K$, subtract an explicit shift from its largest eigenvalue and take the positive part. These numbers converge to a limit $\beta(K)$.

- A metric exists exactly when $\beta(K)>0$.
- In that case, $1/\beta(K)$ is the least possible maximum length dilation, and a metric attains it.

The criterion involves a limit. In fact, even a negative constant can be matched through any prescribed finite number of harmonic degrees by the curvature of a smooth metric.

## Reading the proof

| Question | Paper | Lean |
| --- | --- | --- |
| Which metric and curvature are being tested? | [Theorem 1.1](nirenberg.pdf#page=1) | [Chart formula and equivalence](ProofAtlas/Nirenberg/Original.lean#L23) |
| Why does a sequence of approximate solutions yield a metric? | [Proposition 2.2](nirenberg.pdf#page=3) | [Compactness](ProofAtlas/Nirenberg/Closure.lean#L76) and [attainment](ProofAtlas/Nirenberg/Dilation.lean#L24) |
| Why do the matrix scores converge? | [Sections 3–4](nirenberg.pdf#page=4) | [Spectral argument](docs/spectral.md) and [limit](ProofAtlas/Nirenberg/Main.lean#L47) |
| What can finite data rule out? | [Section 5](nirenberg.pdf#page=7) | [Obstructions at bounded dilation](docs/effective-259.md) |
| How much does matching finitely many coefficients cost? | [Theorem 1.2 and Section 6](nirenberg.pdf#page=7) | [Interpolation and Sobolev closure](docs/sharp-topology.md) |

## Reproduce the proof

Run from this repository’s root with [elan](https://github.com/leanprover/elan), Git and Python 3. The full verification uses Linux with bubblewrap enabled.

```sh
lake exe cache get
lake build
./verification/verify.sh
```

[Challenge.lean](Challenge.lean) states the seven compared theorems using only Mathlib. The [verification guide](docs/verification.md) covers the 133 proof modules, the comparison with these statements and the kernel replay. The [statement map](formalization.yaml) records which declarations correspond to the paper.

## Reproduce the paper

[Source comparison](verification.md) · [Exact arithmetic](verify.py) · [Recorded output](checks.log)

The finite checks use Python 3.12 and SymPy 1.14.0. The PDF build uses pdfLaTeX with the AMS and Latin Modern packages, Bash and Poppler.

```sh
python3 -m pip install -r requirements.txt
./verification/check_sources.sh
bash build.sh
```

The [original manuscript](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/80a4dcf191c5ddde409642495ace6a82e4e6af53/problems/259) was developed by ChatGPT at Wentao Li’s request. The [Lean development](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/4d6b603af1311d59b90d7179bacdc96087a5352c/lean/ProofAtlas/Nirenberg) used OpenAI Codex. The statements in `Challenge.lean` and the modules that connect them to the library were written with Claude Code. Please cite the paper and include the commit when referring to the formalization.

## License

The code and the paper are available under the [Apache License 2.0](LICENSE).
