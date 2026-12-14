# A Counterexample to a Conjecture of Kim and Lew on Bounded-Independence Complexes

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24918282](https://doi.org/10.5281/zenodo.24918282)  
**Source Problem:** [arXiv:1912.12605](https://arxiv.org/abs/1912.12605)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Let G = (V, E) be a graph, n >= 1 an integer, and I_n(G) the simplicial complex of subsets of V(G) that do not contain an independent set of size n. Kim and Lew (Israel J. Math. 249, 2022; arXiv:1912.12605) conjectured that for every graph G with maximum degree at most Delta and every independent set A subseteq V with |A| = n - 1, the collapsibility number of the link lk(I_n(G), A) is at most floor((n - 1) Delta / 2) (Conjecture 8.1). We present a connected 10-vertex 3-regular graph G and a 3-element independent set A such that lk(I_4(G), A) is homotopy equivalent to S^4 and has collapsibility number 5 > 4 = floor(3 · 3 / 2), refuting Conjecture 8.1 and attaining simultaneous minimality in n, Delta, and |V|. Taking k disjoint copies of G yields 3-regular graphs with n = 3k + 1 for every k >= 1 whose link collapsibility number is 5k, exceeding floor((n - 1) Delta / 2) = floor(9k / 2) by ceil(k / 2).

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 5 Lean modules (941 lines total), including the 158-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (158 lines, SHA-256 `865b8ac55bfecff2…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `KimLew1912.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `KimLew1912.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `KimLew1912.IsSimplicialComplex` | Abstract simplicial complex X on Fin m (downward-closed family of subsets) |
| `KimLew1912.IsMaximalFace` | Maximal face (facet) tau of X |
| `KimLew1912.IsFreeFaceIn` | Free face sigma of X with unique maximal superface tau |
| `KimLew1912.ElemDCollapse` | Elementary d-collapse X ->^sigma X' with |sigma| <= d |
| `KimLew1912.IsDCollapsible` | d-collapsibility C(X) <= d (finite sequence of elementary d-collapses to the void complex) |
| `KimLew1912.simplicialLink` | Link lk(X, tau) = {sigma in X : sigma cap tau = empty, sigma cup tau in X} |
| `KimLew1912.IsIndepSet` | Independent vertex subset I in a simple graph G |
| `KimLew1912.indepBoundedComplex` | Bounded-independence complex I_n(G) = {U subseteq V : alpha(G[U]) < n} |
| `KimLew1912.HasMaxDegreeAtMost` | Maximum degree at most Delta |
| `KimLew1912.LinkCollapsibilityConjecture` | Conjecture 8.1 of Kim and Lew: C(lk(I_n(G), A)) <= floor((n - 1) * Delta / 2) |
| `KimLew1912.witnessG` | 10-vertex 3-regular planar counterexample graph G (truncated K_4 with claw center 3 and A = {0, 1, 2}) |
| `KimLew1912.kl_witness_link` | Degree bound Delta <= 3, independence of A = {0, 1, 2}, and characterization of lk(I_4(G), A) as subsets of W = {3,...,9} avoiding M_1 and M_2 (Lemma 2) |
| `KimLew1912.kl_not_collapsible_four` | Preserved 12-facet invariant Z_1 or Z_2 under elementary 4-collapses proving C(lk(I_4(G), A)) >= 5 (Lemma 3 and lower bound of Proposition 4) |
| `KimLew1912.answer` | Bool.false (negative resolution of Conjecture 8.1) |
| `KimLew1912.main_target` | Main theorem: ¬ LinkCollapsibilityConjecture (refutation of Conjecture 8.1) |

**Scope:** Proves ¬ LinkCollapsibilityConjecture (with answer := false), constructing the explicit 10-vertex 3-regular graph witnessG and independent 3-set {0, 1, 2} and proving that lk(I_4(witnessG), {0, 1, 2}) is not 4-collapsible (whereas floor((4 - 1) * 3 / 2) = 4). Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** The counterexample construction and refutation ¬ LinkCollapsibilityConjecture (Theorem 1(i), Lemma 2, Lemma 3, and the lower bound C(X) >= 5 of Proposition 4) are completely mechanized in Lean using only standard axioms (Defs.lean, WitnessLink.lean, CollapseObstruction.lean, Solution.lean). The upper bound C(X) <= 5, homotopy/Alexander-duality remark (Remark 5), parameter minimality (Proposition 6), join subadditivity (Lemma 7), and k-fold disjoint-union amplification (Proposition 8) are proved in prose in the Research Note (and cross-checked computationally in scripts/verify_alt.py).

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=5 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `865b8ac55bfecff2…`, `Defs.lean` `31a7a2c619a9bce2…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/kim-lew-1912-12605-c81
cd kim-lew-1912-12605-c81
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms KimLew1912.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`CollapseObstruction.lean`](CollapseObstruction.lean), [`WitnessLink.lean`](WitnessLink.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_kim_lew_1912_12605_c81,
  author       = {Linh V. H. Le},
  title        = {A Counterexample to a Conjecture of Kim and Lew on Bounded-Independence Complexes},
  year         = {2026},
  doi          = {10.5281/zenodo.24918282},
  url          = {https://doi.org/10.5281/zenodo.24918282}
}
```
