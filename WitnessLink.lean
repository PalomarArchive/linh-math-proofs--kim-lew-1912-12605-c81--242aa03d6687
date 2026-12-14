module

public import Defs

@[expose] public section

namespace KimLew1912

/-- Boolean adjacency predicate of the 10-vertex 3-regular counterexample graph `G` (`PROOF.md`,
Section 1): claw at `3` (`{0,3},{1,3},{2,3}`), disjoint triangles `{0,4,5}`, `{1,6,7}`, `{2,8,9}`,
and cross-edges `{5,6}`, `{7,9}`, `{4,8}`. -/
def witnessAdj (u v : Fin 10) : Bool :=
  match u.val, v.val with
  | 0, 3 | 0, 4 | 0, 5 => true
  | 1, 3 | 1, 6 | 1, 7 => true
  | 2, 3 | 2, 8 | 2, 9 => true
  | 3, 0 | 3, 1 | 3, 2 => true
  | 4, 0 | 4, 5 | 4, 8 => true
  | 5, 0 | 5, 4 | 5, 6 => true
  | 6, 1 | 6, 5 | 6, 7 => true
  | 7, 1 | 7, 6 | 7, 9 => true
  | 8, 2 | 8, 4 | 8, 9 => true
  | 9, 2 | 9, 7 | 9, 8 => true
  | _, _ => false

/-- Concrete 10-vertex 3-regular simple graph refuting Conjecture 8.1 at `n = 4, Δ = 3`. -/
def witnessG : SimpleGraph (Fin 10) where
  Adj u v := witnessAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelWitnessAdj : DecidableRel witnessG.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (witnessAdj u v = true))

private def wlNbr (v : Fin 10) : Finset (Fin 10) :=
  match v.val with
  | 0 => {3, 4, 5}
  | 1 => {3, 6, 7}
  | 2 => {3, 8, 9}
  | 3 => {0, 1, 2}
  | 4 => {0, 5, 8}
  | 5 => {0, 4, 6}
  | 6 => {1, 5, 7}
  | 7 => {1, 6, 9}
  | 8 => {2, 4, 9}
  | _ => {2, 7, 8}

private def wlA : Finset (Fin 10) := {0, 1, 2}
private def wlW : Finset (Fin 10) := {3, 4, 5, 6, 7, 8, 9}
private def wlM1 : Finset (Fin 10) := {3, 4, 6, 9}
private def wlM2 : Finset (Fin 10) := {3, 5, 7, 8}
private def wlS3 : Finset (Fin 10) := {3}
private def wlT0 : Finset (Fin 10) := {0, 4, 5}
private def wlT1 : Finset (Fin 10) := {1, 6, 7}
private def wlT2 : Finset (Fin 10) := {2, 8, 9}

private theorem wlNbr_mem_iff : ∀ v u : Fin 10, u ∈ wlNbr v ↔ witnessG.Adj v u := by
  decide

private theorem wlNbr_card_le : ∀ v : Fin 10, (wlNbr v).card ≤ 3 := by
  decide

private theorem witnessG_maxDegree : HasMaxDegreeAtMost witnessG 3 :=
  fun v ↦ ⟨wlNbr v, wlNbr_mem_iff v, wlNbr_card_le v⟩

private theorem witnessG_indep_A : IsIndepSet witnessG wlA := by
  intro u v
  revert u v
  decide

private theorem witnessG_card_A : wlA.card = 3 := by
  decide

private theorem wlM1_card : wlM1.card = 4 := by
  decide

private theorem wlM2_card : wlM2.card = 4 := by
  decide

private theorem wlM1_indep : IsIndepSet witnessG wlM1 := by
  intro u v
  revert u v
  decide

private theorem wlM2_indep : IsIndepSet witnessG wlM2 := by
  intro u v
  revert u v
  decide

private theorem wl_inter_clique_le_one {I C : Finset (Fin 10)} (hind : IsIndepSet witnessG I)
    (hcl : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → witnessG.Adj u v) : (I ∩ C).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  by_contra hne
  rcases Finset.mem_inter.mp hu with ⟨huI, huC⟩
  rcases Finset.mem_inter.mp hv with ⟨hvI, hvC⟩
  exact hind huI hvI (hcl u huC v hvC hne)

private theorem wlS3_clique : ∀ u ∈ wlS3, ∀ v ∈ wlS3, u ≠ v → witnessG.Adj u v := by decide
private theorem wlT0_clique : ∀ u ∈ wlT0, ∀ v ∈ wlT0, u ≠ v → witnessG.Adj u v := by decide
private theorem wlT1_clique : ∀ u ∈ wlT1, ∀ v ∈ wlT1, u ≠ v → witnessG.Adj u v := by decide
private theorem wlT2_clique : ∀ u ∈ wlT2, ∀ v ∈ wlT2, u ≠ v → witnessG.Adj u v := by decide

private theorem wl_univ_part :
    ∀ x : Fin 10, x ∈ wlS3 ∨ x ∈ wlT0 ∨ x ∈ wlT1 ∨ x ∈ wlT2 := by
  decide

private theorem wl_transversal_cases :
    ∀ x0 ∈ wlT0, ∀ x1 ∈ wlT1, ∀ x2 ∈ wlT2,
      ¬ witnessG.Adj 3 x0 →
      ¬ witnessG.Adj 3 x1 →
      ¬ witnessG.Adj 3 x2 →
      ¬ witnessG.Adj x0 x1 →
      ¬ witnessG.Adj x0 x2 →
      ¬ witnessG.Adj x1 x2 →
      (({3} ∪ {x0}) ∪ ({x1} ∪ {x2}) : Finset (Fin 10)) = wlM1 ∨
        (({3} ∪ {x0}) ∪ ({x1} ∪ {x2}) : Finset (Fin 10)) = wlM2 := by
  decide

private theorem witnessG_indep_four_only {I : Finset (Fin 10)} (hcard : I.card = 4)
    (hind : IsIndepSet witnessG I) : I = wlM1 ∨ I = wlM2 := by
  have hdecomp : I = ((I ∩ wlS3) ∪ (I ∩ wlT0)) ∪ ((I ∩ wlT1) ∪ (I ∩ wlT2)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hxI
      rcases wl_univ_part x with h3 | h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hxI, h3⟩)
      · exact Or.inl (Or.inr ⟨hxI, h0⟩)
      · exact Or.inr (Or.inl ⟨hxI, h1⟩)
      · exact Or.inr (Or.inr ⟨hxI, h2⟩)
    · rintro ((⟨hxI, _⟩ | ⟨hxI, _⟩) | (⟨hxI, _⟩ | ⟨hxI, _⟩)) <;> exact hxI
  have hc3 : (I ∩ wlS3).card ≤ 1 := wl_inter_clique_le_one hind wlS3_clique
  have hc0 : (I ∩ wlT0).card ≤ 1 := wl_inter_clique_le_one hind wlT0_clique
  have hc1 : (I ∩ wlT1).card ≤ 1 := wl_inter_clique_le_one hind wlT1_clique
  have hc2 : (I ∩ wlT2).card ≤ 1 := wl_inter_clique_le_one hind wlT2_clique
  have hd_card : I.card = (((I ∩ wlS3) ∪ (I ∩ wlT0)) ∪ ((I ∩ wlT1) ∪ (I ∩ wlT2))).card :=
    congrArg Finset.card hdecomp
  have hu0 : (((I ∩ wlS3) ∪ (I ∩ wlT0)) ∪ ((I ∩ wlT1) ∪ (I ∩ wlT2))).card ≤
      ((I ∩ wlS3) ∪ (I ∩ wlT0)).card + ((I ∩ wlT1) ∪ (I ∩ wlT2)).card :=
    Finset.card_union_le _ _
  have hu1 : ((I ∩ wlS3) ∪ (I ∩ wlT0)).card ≤ (I ∩ wlS3).card + (I ∩ wlT0).card :=
    Finset.card_union_le _ _
  have hu2 : ((I ∩ wlT1) ∪ (I ∩ wlT2)).card ≤ (I ∩ wlT1).card + (I ∩ wlT2).card :=
    Finset.card_union_le _ _
  have heq3 : (I ∩ wlS3).card = 1 := by omega
  have heq0 : (I ∩ wlT0).card = 1 := by omega
  have heq1 : (I ∩ wlT1).card = 1 := by omega
  have heq2 : (I ∩ wlT2).card = 1 := by omega
  obtain ⟨x3, hx3⟩ := Finset.card_eq_one.mp heq3
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp heq0
  obtain ⟨x1, hx1⟩ := Finset.card_eq_one.mp heq1
  obtain ⟨x2, hx2⟩ := Finset.card_eq_one.mp heq2
  have hx3_mem : x3 ∈ I ∩ wlS3 := hx3 ▸ Finset.mem_singleton_self x3
  have hx0_mem : x0 ∈ I ∩ wlT0 := hx0 ▸ Finset.mem_singleton_self x0
  have hx1_mem : x1 ∈ I ∩ wlT1 := hx1 ▸ Finset.mem_singleton_self x1
  have hx2_mem : x2 ∈ I ∩ wlT2 := hx2 ▸ Finset.mem_singleton_self x2
  rcases Finset.mem_inter.mp hx3_mem with ⟨hx3I, hx3S⟩
  rcases Finset.mem_inter.mp hx0_mem with ⟨hx0I, hx0T⟩
  rcases Finset.mem_inter.mp hx1_mem with ⟨hx1I, hx1T⟩
  rcases Finset.mem_inter.mp hx2_mem with ⟨hx2I, hx2T⟩
  have hx3_eq : x3 = 3 := Finset.mem_singleton.mp hx3S
  subst hx3_eq
  rw [hx3, hx0, hx1, hx2] at hdecomp
  rw [hdecomp]
  exact wl_transversal_cases x0 hx0T x1 hx1T x2 hx2T
    (hind hx3I hx0I) (hind hx3I hx1I) (hind hx3I hx2I)
    (hind hx0I hx1I) (hind hx0I hx2I) (hind hx1I hx2I)

private theorem wl_notMem_A_imp_mem_W : ∀ v : Fin 10, v ∉ wlA → v ∈ wlW := by decide
private theorem wl_mem_W_imp_notMem_A : ∀ v : Fin 10, v ∈ wlW → v ∉ wlA := by decide
private theorem wl_mem_M1_imp_notMem_A : ∀ v : Fin 10, v ∈ wlM1 → v ∉ wlA := by decide
private theorem wl_mem_M2_imp_notMem_A : ∀ v : Fin 10, v ∈ wlM2 → v ∉ wlA := by decide

private theorem witnessG_link_eq :
    simplicialLink (indepBoundedComplex witnessG 4) wlA =
      {σ : Finset (Fin 10) | σ ⊆ wlW ∧ ¬ wlM1 ⊆ σ ∧ ¬ wlM2 ⊆ σ} := by
  ext σ
  constructor
  · rintro ⟨hσI4, hdisj, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      exact wl_notMem_A_imp_mem_W v (Finset.disjoint_left.mp hdisj hv)
    · intro hM1σ
      exact hσI4 ⟨wlM1, hM1σ, wlM1_card, wlM1_indep⟩
    · intro hM2σ
      exact hσI4 ⟨wlM2, hM2σ, wlM2_card, wlM2_indep⟩
  · rintro ⟨hσW, hnM1, hnM2⟩
    have hσA : ¬ ∃ I : Finset (Fin 10), I ⊆ σ ∪ wlA ∧ I.card = 4 ∧ IsIndepSet witnessG I := by
      rintro ⟨I, hIsub, hIcard, hIind⟩
      rcases witnessG_indep_four_only hIcard hIind with rfl | rfl
      · apply hnM1
        intro v hv
        rcases Finset.mem_union.mp (hIsub hv) with hvσ | hvA
        · exact hvσ
        · exact absurd hvA (wl_mem_M1_imp_notMem_A v hv)
      · apply hnM2
        intro v hv
        rcases Finset.mem_union.mp (hIsub hv) with hvσ | hvA
        · exact hvσ
        · exact absurd hvA (wl_mem_M2_imp_notMem_A v hv)
    refine ⟨?_, ?_, hσA⟩
    · rintro ⟨I, hIσ, hIcard, hIind⟩
      exact hσA ⟨I, Finset.Subset.trans hIσ Finset.subset_union_left, hIcard, hIind⟩
    · exact Finset.disjoint_left.mpr fun v hvσ ↦ wl_mem_W_imp_notMem_A v (hσW hvσ)

/-- Graph hypotheses and explicit characterization of `lk(I_4(witnessG), {0, 1, 2})`
(`PROOF.md`, Section 1 and Lemmas 1–2). -/
theorem kl_witness_link :
    HasMaxDegreeAtMost witnessG 3 ∧
      IsIndepSet witnessG ({0, 1, 2} : Finset (Fin 10)) ∧
      ({0, 1, 2} : Finset (Fin 10)).card = 3 ∧
      simplicialLink (indepBoundedComplex witnessG 4) ({0, 1, 2} : Finset (Fin 10)) =
        {σ : Finset (Fin 10) |
          σ ⊆ ({3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) ∧
            ¬ ({3, 4, 6, 9} : Finset (Fin 10)) ⊆ σ ∧
            ¬ ({3, 5, 7, 8} : Finset (Fin 10)) ⊆ σ} :=
  ⟨witnessG_maxDegree, witnessG_indep_A, witnessG_card_A, witnessG_link_eq⟩

end KimLew1912

end
