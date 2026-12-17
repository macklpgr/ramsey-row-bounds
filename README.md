# A diagonal Ramsey bound below 3.105ᵏ

Mack Grenfell · 17 December 2026 · Preprint

[Read the paper](paper/main.pdf) · [Check the theorem](lean/Endpoint.lean) · [Replay the proof](#replay-the-proof) · [Cite this version](CITATION.cff)

Colour every edge of a complete graph red or blue. How many vertices force a set of *k* vertices whose edges are all the same colour? For all sufficiently large *k* this paper proves

$$
R(k,k) \le \lfloor 3.1049885226^k\rfloor.
$$

The proof gives an absolute constant $C$ such that $R(k,m)\le 1+\lfloor\exp(0.56650500947(k+m)+C)\rfloor$ for all positive orders. It gives no explicit starting value of *k* for the decimal bound.

## What changes in the proof

[Toru Tanaka](https://hexagonmath.org/2612.02856v1) obtained a base of 3.115 using two simultaneous neighbourhoods. Here each possible pivot gives four inequalities. We take the strongest one **at that pivot**, before summing over the pivots. This keeps differences between the two colours that could otherwise cancel.

Section 2 proves a sharp inequality for that difference. Two points suffice to show why the penalty cannot be reduced. Section 3 explains how to use two slopes, even though one of the tests has a positive error allowance. The sharpness statement concerns that inequality alone. The best possible Ramsey base remains open.

## Where to inspect the argument

| Question | Source |
| --- | --- |
| Does the statement actually quantify over every edge colouring? | [precisionColours and unequal](lean/Endpoint.lean) |
| What does the least forcing order mean? | [Forces and diagonal](lean/Ramsey.lean) and [leastForcing](lean/Growth.lean) |
| What is the exact exponential rate bound? | [endpointRamsey](lean/Endpoint.lean) and [growth](lean/Growth.lean) |
| Why does the row inequality hold? | [sharp_product](lean/PushMixed.lean) and [two-point necessity](lean/Optimal.lean) |
| How do the four tests contradict each other? | [tests_impossible](lean/PushAverage.lean) |
| Where are the polynomial witnesses? | [Cloud](lean/Cloud.lean) and [Rain](lean/Rain.lean) |
| Where do the 18 final intervals close? | [PushResult](lean/PushResult.lean) |

The explicit colouring theorem reads only entries with $i<j$ and produces a set of exactly $k$ vertices. The Lean proof covers the combinatorial implication and all numerical witnesses needed for the bound. The prose also discusses the full two-slope tradeoff. Lean checks the instance used by the certificate.

## Replay the proof

Use a clean checkout of this version, Python 3.10 or newer and Lean 4.35.0 via elan. The first Lake command obtains the pinned dependencies and their cache. Allow space for Mathlib. The replay builds the local modules into a new temporary directory and discards those objects on exit.

```sh
git clone --branch v1 --depth 1 https://github.com/macklpgr/ramsey-row-bounds.git
cd ramsey-row-bounds
shasum -a 256 -c SHA256SUMS
cd lean
lake exe cache get
lake env python3 verify.py -j 2
```

Use `-j 1` on machines with limited memory. The driver checks the axiom lists against `propext`, `Classical.choice` and `Quot.sound`. The [release checks](verification/) used the pinned Mathlib cache and fresh local objects. No Python calculation is assumed by Lean.

Two quicker checks use only the Python standard library. Run them at the repository root with assertions enabled.

```sh
python3 check.py
python3 stress.py
```

The first independently bounds logarithms and exponentials with rational arithmetic, checking 9,316 cells and 144 prices in the final extension. The second tests 32,955 rank-one profiles and gives counterexamples to several tempting changes, including replacing 0.165 by 0.166. Neither script alone establishes a Ramsey bound.

To rebuild the paper, run `cd paper` and `SOURCE_DATE_EPOCH=1797541200 tectonic -X compile main.tex`. The single TeX file contains its references.

## Provenance and reuse

Mack Grenfell directed the project. OpenAI Codex agents using GPT-6.3 Astra developed the argument, searched for certificates, formalised the proof, tested possible counterexamples and wrote the manuscript. The text is primarily AI-generated. This preprint has not been peer reviewed. Please report errors with a theorem or file reference in [Issues](https://github.com/macklpgr/ramsey-row-bounds/issues).

The [paper](paper/) is © 2026 Mack Grenfell, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code is [MIT licensed](LICENSE). The 35 modules under [DiagonalRamseyImpl](lean/DiagonalRamseyImpl/) are unchanged from [Toru Tanaka’s source at d4c86f1](https://github.com/truth-mines/diagonal-ramsey-bound/tree/d4c86f1d9d70b650e6f0175f1dd542f06734247d). The extensions adapt that proof, including the starting family, graph induction, local estimates and certificate checks. The [original MIT notice](lean/UPSTREAM-LICENSE) applies to the upstream code and its adaptations.
