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

end KimLew1912

end
