# Review guide: A Counterexample to a Conjecture of Kim and Lew on Bounded-Independence Complexes

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24918282](https://doi.org/10.5281/zenodo.24918282)
- **Source problem:** [arXiv:1912.12605](https://arxiv.org/abs/1912.12605)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 158 | `865b8ac55bfecff2dfe118219f99ee669b50151b94c4856481eb3119ac59c80d` |
| [`Defs.lean`](Defs.lean) | 94 | `31a7a2c619a9bce2f733a1e49c3a3d374cf8e36f2c1b4c9307e4101fa3677d42` |
| [`comparator.json`](comparator.json) | 15 | `c987f0cb460685ba681edeca73a243b53434ee12b3d54cff3b2ed8a32801e7c2` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `KimLew1912.main_target`
- **Exported answer/definition(s):** `KimLew1912.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Basic

@[expose] public section

namespace KimLew1912

/-- Downward-closed finite abstract simplicial complex on `Fin m` (`arXiv:1912.12605v1`, Section 2.1,
p. 4): if `τ ∈ X` and `σ ⊆ τ`, then `σ ∈ X`. -/
def IsSimplicialComplex {m : ℕ} (X : Set (Finset (Fin m))) : Prop :=
  ∀ ⦃τ σ : Finset (Fin m)⦄, τ ∈ X → σ ⊆ τ → σ ∈ X

/-- Maximal face (facet) of a family `X` of subsets of `Fin m` (`arXiv:1912.12605v1`, Section 1, p. 1):
`τ ∈ X` and no strictly larger face of `X` contains `τ`. -/
def IsMaximalFace {m : ℕ} (X : Set (Finset (Fin m))) (τ : Finset (Fin m)) : Prop :=
  τ ∈ X ∧ ∀ ⦃η : Finset (Fin m)⦄, η ∈ X → τ ⊆ η → η = τ

/-- Free face of `X` with witnessing unique maximal superface `τ` (`arXiv:1912.12605v1`, Section 1,
p. 1): `σ ∈ X`, `τ` is a maximal face of `X` with `σ ⊆ τ`, and `τ` is the unique maximal face of `X`
containing `σ`. -/
def IsFreeFaceIn {m : ℕ} (X : Set (Finset (Fin m))) (σ τ : Finset (Fin m)) : Prop :=
  σ ∈ X ∧ IsMaximalFace X τ ∧ σ ⊆ τ ∧
    ∀ ⦃τ' : Finset (Fin m)⦄, IsMaximalFace X τ' → σ ⊆ τ' → τ' = τ

/-- Elementary `d`-collapse `X →^σ X'` (`arXiv:1912.12605v1`, Section 1, p. 1): there is a free face
`σ` of `X` with `|σ| ≤ d` (contained in unique maximal face `τ`) such that
`X' = X \ {η ∈ X : σ ⊆ η ⊆ τ}`. -/
def ElemDCollapse {m : ℕ} (d : ℕ) (X X' : Set (Finset (Fin m))) : Prop :=
  ∃ σ τ : Finset (Fin m),
    IsFreeFaceIn X σ τ ∧ σ.card ≤ d ∧ X' = {η ∈ X | ¬ (σ ⊆ η ∧ η ⊆ τ)}

/-- `d`-collapsibility (`arXiv:1912.12605v1`, Section 1, p. 1, due to Wegner 1975): there exists a
finite sequence of `k ≥ 0` elementary `d`-collapses `X = seq 0 → seq 1 → ⋯ → seq k = ∅` reducing `X`
to the void complex `∅`. Because `IsDCollapsible` is monotone in `d` (`sanity_complete_and_mono`),
`C(X) ≤ d` is equivalent to `IsDCollapsible d X`. -/
def IsDCollapsible {m : ℕ} (d : ℕ) (X : Set (Finset (Fin m))) : Prop :=
  ∃ (k : ℕ) (seq : ℕ → Set (Finset (Fin m))),
    seq 0 = X ∧ seq k = ∅ ∧ ∀ i : ℕ, i < k → ElemDCollapse d (seq i) (seq (i + 1))

/-- Link of `τ` in `X` (`arXiv:1912.12605v1`, Section 2.1, p. 5):
`lk(X, τ) = {σ ∈ X : σ ∩ τ = ∅, σ ∪ τ ∈ X}`. -/
def simplicialLink {m : ℕ} (X : Set (Finset (Fin m))) (τ : Finset (Fin m)) :
    Set (Finset (Fin m)) :=
  {σ : Finset (Fin m) | σ ∈ X ∧ Disjoint σ τ ∧ σ ∪ τ ∈ X}

/-- Independent vertex subset in a simple graph `G` (`arXiv:1912.12605v1`, Section 1, p. 1): no two
vertices in `I` are adjacent in `G`. -/
def IsIndepSet {m : ℕ} (G : SimpleGraph (Fin m)) (I : Finset (Fin m)) : Prop :=
  ∀ ⦃u v : Fin m⦄, u ∈ I → v ∈ I → ¬ G.Adj u v

/-- Bounded-independence complex `I_n(G)` (`arXiv:1912.12605v1`, Abstract & Section 1, pp. 1–2): for
`n ≥ 1`, the abstract simplicial complex of vertex subsets `U ⊆ V` that do not contain an independent
set of size `n` in `G` (equivalently `α(G[U]) < n`). -/
def indepBoundedComplex {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) : Set (Finset (Fin m)) :=
  {U : Finset (Fin m) | ¬ ∃ I : Finset (Fin m), I ⊆ U ∧ I.card = n ∧ IsIndepSet G I}

/-- Maximum degree at most `Δ` (`arXiv:1912.12605v1`, Section 2.3, p. 6), stated without requiring a
`DecidableRel G.Adj` parameter (see `sanity_maxDegree_iff_degree_le`): every vertex `v` has open
neighborhood `{u | G.Adj v u}` of size at most `Δ`. -/
def HasMaxDegreeAtMost {m : ℕ} (G : SimpleGraph (Fin m)) (Δ : ℕ) : Prop :=
  ∀ v : Fin m, ∃ N : Finset (Fin m), (∀ u : Fin m, u ∈ N ↔ G.Adj v u) ∧ N.card ≤ Δ

/-- Conjecture 8.1 of Kim and Lew (`arXiv:1912.12605v1`, Section 8, p. 31; *Israel J. Math.* 249
(2022), 83–120): for every simple graph `G` with maximum degree at most `Δ`, every integer `n ≥ 1`,
and every independent set `A` of size `n - 1` in `G`, `C(lk(I_n(G), A)) ≤ ⌊(n - 1)Δ / 2⌋`, i.e.
`lk(I_n(G), A)` is `⌊(n - 1)Δ / 2⌋`-collapsible. -/
def LinkCollapsibilityConjecture : Prop :=
  ∀ (m Δ n : ℕ) (G : SimpleGraph (Fin m)) (A : Finset (Fin m)),
    1 ≤ n →
    HasMaxDegreeAtMost G Δ →
    IsIndepSet G A →
    A.card = n - 1 →
    IsDCollapsible (((n - 1) * Δ) / 2) (simplicialLink (indepBoundedComplex G n) A)

/-- Boolean adjacency predicate of the 3-vertex path `P_3` on `Fin 3` (center `0` adjacent to `1, 2`). -/
def p3Adj (u v : Fin 3) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 0)

/-- Concrete 3-vertex path graph `P_3` (`K_{1,2}` on `Fin 3`, maximum degree `2`), witnessing tightness
`C(lk(I_2(P_3), {0})) = 1 = ⌊(2 - 1) · 2 / 2⌋` in `SanitySolution.lean`. -/
def p3Graph : SimpleGraph (Fin 3) where
  Adj u v := p3Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Sanity anchor 1 (Source Section 1, p. 2): `I_1(G) = {∅}` for every graph `G`. -/
theorem sanity_I1_eq_singleton_empty {m : ℕ} (G : SimpleGraph (Fin m)) :
    indepBoundedComplex G 1 = {∅} := by
  sorry

/-- Sanity anchor 2 (Source Section 1, p. 2): `I_2(G)` is the clique complex of `G`. -/
theorem sanity_I2_iff_clique {m : ℕ} (G : SimpleGraph (Fin m)) (U : Finset (Fin m)) :
    U ∈ indepBoundedComplex G 2 ↔ G.IsClique (U : Set (Fin m)) := by
  sorry

/-- Sanity anchor 3 (Source Section 1, p. 2): `I_n(G)` is downward-closed. -/
theorem sanity_indepBoundedComplex_isSimplicial {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) :
    IsSimplicialComplex (indepBoundedComplex G n) := by
  sorry

/-- Sanity anchor 4 (Source Section 2.1, p. 5): `lk(X, τ)` is downward-closed whenever `X` is, and
`lk(X, τ) = ∅` whenever `τ ∉ X`. -/
theorem sanity_link_properties {m : ℕ} {X : Set (Finset (Fin m))} (hX : IsSimplicialComplex X)
    (τ : Finset (Fin m)) :
    IsSimplicialComplex (simplicialLink X τ) ∧ (τ ∉ X → simplicialLink X τ = ∅) := by
  sorry

/-- Sanity anchor 5 (Section 2.3, p. 6): `HasMaxDegreeAtMost G Δ` agrees with Mathlib's `G.degree`. -/
theorem sanity_maxDegree_iff_degree_le {m Δ : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    HasMaxDegreeAtMost G Δ ↔ ∀ v : Fin m, G.degree v ≤ Δ := by
  sorry

/-- Sanity anchor 6 (Source Section 2.1, p. 5 & Proof of Prop. 3.7, p. 11): the complete simplex
`2^U = {σ | σ ⊆ U}` is `0`-collapsible, and `d`-collapsibility is monotone in `d`. -/
theorem sanity_complete_and_mono {m : ℕ} (U : Finset (Fin m)) :
    IsDCollapsible 0 {σ : Finset (Fin m) | σ ⊆ U} ∧
      ∀ {d₁ d₂ : ℕ} {X : Set (Finset (Fin m))}, d₁ ≤ d₂ → IsDCollapsible d₁ X → IsDCollapsible d₂ X := by
  sorry

/-- Sanity anchor 7 (Source Proposition 5.5, p. 17): Conjecture 8.1 holds at `n = 1` for all `G, Δ`. -/
theorem sanity_conjecture_n_eq_one (m Δ : ℕ) (G : SimpleGraph (Fin m)) (A : Finset (Fin m))
    (hA : A.card = 0) :
    IsDCollapsible 0 (simplicialLink (indepBoundedComplex G 1) A) := by
  sorry

/-- Sanity anchor 8 (Source Theorem 1.7 / Prop. 5.5 tightness on `P_3` at `n = 2, Δ = 2`):
`P_3` has max degree at most `2`, `{0}` is an independent `(2 - 1)`-set, and
`lk(I_2(P_3), {0}) = {∅, {1}, {2}}` is `1`-collapsible (`⌊1 · 2 / 2⌋ = 1`) but NOT `0`-collapsible
(`C(lk(I_2(P_3), {0})) = 1`). -/
theorem sanity_p3_link_exact_one :
    HasMaxDegreeAtMost p3Graph 2 ∧
      IsIndepSet p3Graph {0} ∧
      simplicialLink (indepBoundedComplex p3Graph 2) {0} = {∅, {1}, {2}} ∧
      IsDCollapsible 1 (simplicialLink (indepBoundedComplex p3Graph 2) {0}) ∧
      ¬ IsDCollapsible 0 (simplicialLink (indepBoundedComplex p3Graph 2) {0}) := by
  sorry

/-- Open truth value of `LinkCollapsibilityConjecture` (Conjecture 8.1): `true` if the bound holds
for all finite simple graphs, `Δ ≥ 0`, `n ≥ 1`, and independent `(n - 1)`-sets `A`; `false` if a
counterexample exists. -/
def answer : Bool := sorry

/-- Main target: settle Conjecture 8.1 of Kim and Lew (`arXiv:1912.12605v1`, Section 8, p. 31;
*Israel J. Math.* 249 (2022), 83–120) either affirmatively (`answer = true`) or negatively
(`answer = false`). -/
theorem main_target :
    if answer then LinkCollapsibilityConjecture else ¬ LinkCollapsibilityConjecture := by
  sorry

end KimLew1912

end
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves ¬ LinkCollapsibilityConjecture (with answer := false), constructing the explicit 10-vertex 3-regular graph witnessG and independent 3-set {0, 1, 2} and proving that lk(I_4(witnessG), {0, 1, 2}) is not 4-collapsible (whereas floor((4 - 1) * 3 / 2) = 4). Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** The counterexample construction and refutation ¬ LinkCollapsibilityConjecture (Theorem 1(i), Lemma 2, Lemma 3, and the lower bound C(X) >= 5 of Proposition 4) are completely mechanized in Lean using only standard axioms (Defs.lean, WitnessLink.lean, CollapseObstruction.lean, Solution.lean). The upper bound C(X) <= 5, homotopy/Alexander-duality remark (Remark 5), parameter minimality (Proposition 6), join subadditivity (Lemma 7), and k-fold disjoint-union amplification (Proposition 8) are proved in prose in the Research Note (and cross-checked computationally in scripts/verify_alt.py).
- **Statement divergences from source paper:** None; KimLew1912.LinkCollapsibilityConjecture formalizes Conjecture 8.1 of Kim and Lew (arXiv:1912.12605v1, Section 8, p. 31) verbatim.

## 3. Proof architecture and module map

Defs.lean defines finite abstract simplicial complexes, free faces, elementary d-collapses, d-collapsibility, links, bounded-independence complexes I_n(G), maximum degree bounds, and LinkCollapsibilityConjecture. WitnessLink.lean constructs the 10-vertex 3-regular graph witnessG on Fin 10 (with independent 3-set A = {0, 1, 2}, claw center 3, and 6-cycle on {4,...,9}) and proves kl_witness_link characterizing lk(I_4(witnessG), A) as all subsets of W = {3,...,9} avoiding M_1 = {3, 4, 6, 9} and M_2 = {3, 5, 7, 8}. CollapseObstruction.lean defines the two 12-facet 4-sphere families Z_1 and Z_2, proves that every elementary 4-collapse preserves (Z_1 subseteq Y or Z_2 subseteq Y) by case analysis on the facet size |tau| in {<=4, 5, 6}, and deduces kl_not_collapsible_four. Solution.lean combines kl_witness_link and kl_not_collapsible_four to refute LinkCollapsibilityConjecture.

Total Lean source: **5 modules** (**941 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 158 | `IsSimplicialComplex` (L16), `IsMaximalFace` (L21), `IsFreeFaceIn` (L27), `ElemDCollapse` (L34), `IsDCollapsible` (L42), `simplicialLink` (L48), +16 more |
| [`CollapseObstruction.lean`](CollapseObstruction.lean) | 437 | `kl_not_collapsible_four` (L411) |
| [`Defs.lean`](Defs.lean) | 94 | `IsSimplicialComplex` (L16), `IsMaximalFace` (L21), `IsFreeFaceIn` (L27), `ElemDCollapse` (L34), `IsDCollapsible` (L42), `simplicialLink` (L48), +6 more |
| [`Solution.lean`](Solution.lean) | 30 | `answer` (L13), `main_target` (L16) |
| [`WitnessLink.lean`](WitnessLink.lean) | 222 | `witnessAdj` (L12), `witnessG` (L27), `kl_witness_link` (L209) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=5 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms KimLew1912.main_target'
```
