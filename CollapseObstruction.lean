module

public import Defs

@[expose] public section

namespace KimLew1912

private def klP : Finset (Fin 10) := {4, 6, 9}
private def klQ : Finset (Fin 10) := {5, 7, 8}
private def klW : Finset (Fin 10) := {3, 4, 5, 6, 7, 8, 9}
private def klOmega : Finset (Fin 10) := {4, 5, 6, 7, 8, 9}
private def klM1 : Finset (Fin 10) := {3, 4, 6, 9}
private def klM2 : Finset (Fin 10) := {3, 5, 7, 8}

private def klCharX : Set (Finset (Fin 10)) :=
  {σ : Finset (Fin 10) |
    σ ⊆ ({3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) ∧
      ¬ ({3, 4, 6, 9} : Finset (Fin 10)) ⊆ σ ∧
      ¬ ({3, 5, 7, 8} : Finset (Fin 10)) ⊆ σ}

private def klZ1 : Set (Finset (Fin 10)) :=
  {η : Finset (Fin 10) | ∃ p ∈ klP, ∃ y ∈ klM2, η = klW \ {p, y}}

private def klZ2 : Set (Finset (Fin 10)) :=
  {η : Finset (Fin 10) | ∃ x ∈ klM1, ∃ q ∈ klQ, η = klW \ {x, q}}

private def klZB : Set (Finset (Fin 10)) :=
  {η : Finset (Fin 10) | ∃ p ∈ klP, ∃ q ∈ klQ, η = klW \ {p, q}}

-- Small finite ground facts on `Fin 10` and `Fin 10 × Fin 10` (<= 100 cases each)

private theorem klW_card : klW.card = 7 := by decide
private theorem klOmega_card : klOmega.card = 6 := by decide
private theorem klM1_sub_klW : klM1 ⊆ klW := by decide
private theorem klOmega_sub_klW : klOmega ⊆ klW := by decide
private theorem three_not_mem_klOmega : (3 : Fin 10) ∉ klOmega := by decide

private theorem mem_klOmega_of_klW_ne_three :
    ∀ x : Fin 10, x ∈ klW → x ≠ 3 → x ∈ klOmega := by decide

private theorem mem_klP_or_klM2_of_klW :
    ∀ x : Fin 10, x ∈ klW → x ∈ klP ∨ x ∈ klM2 := by decide

private theorem mem_klM1_or_klQ_of_klW :
    ∀ x : Fin 10, x ∈ klW → x ∈ klM1 ∨ x ∈ klQ := by decide

private theorem mem_klM1_of_klP :
    ∀ p : Fin 10, p ∈ klP → p ∈ klM1 := by decide

private theorem mem_klM2_of_klQ :
    ∀ q : Fin 10, q ∈ klQ → q ∈ klM2 := by decide

private theorem eq_three_or_mem_klQ_of_klM2 :
    ∀ y : Fin 10, y ∈ klM2 → y = 3 ∨ y ∈ klQ := by decide

private theorem eq_three_or_mem_klP_of_klM1 :
    ∀ x : Fin 10, x ∈ klM1 → x = 3 ∨ x ∈ klP := by decide

private theorem ne_of_klP_klM2 :
    ∀ p y : Fin 10, p ∈ klP → y ∈ klM2 → p ≠ y := by decide

private theorem ne_of_klM1_klQ :
    ∀ x q : Fin 10, x ∈ klM1 → q ∈ klQ → x ≠ q := by decide

private theorem sdiff_klM1_klM2_card :
    ∀ a b : Fin 10, a ∈ klM1 → a ≠ 3 → b ∈ klM2 → b ≠ 3 → (klW \ {a, b}).card = 5 := by decide

private theorem sdiff_klP_klM2_card :
    ∀ p y : Fin 10, p ∈ klP → y ∈ klM2 → (klW \ {p, y}).card = 5 := by decide

private theorem sdiff_klM1_klQ_card :
    ∀ x q : Fin 10, x ∈ klM1 → q ∈ klQ → (klW \ {x, q}).card = 5 := by decide

private theorem sdiff_klP_klQ_card :
    ∀ p q : Fin 10, p ∈ klP → q ∈ klQ → (klW \ {p, q}).card = 5 := by decide

private theorem three_mem_sdiff_klP_klQ :
    ∀ p q : Fin 10, p ∈ klP → q ∈ klQ → (3 : Fin 10) ∈ klW \ {p, q} := by decide

private theorem sdiff_klP_three_sub_klOmega :
    ∀ p : Fin 10, p ∈ klP → klW \ {p, 3} ⊆ klOmega := by decide

private theorem sdiff_three_klQ_sub_klOmega :
    ∀ q : Fin 10, q ∈ klQ → klW \ {3, q} ⊆ klOmega := by decide

-- Lemma 2b: downward closure of `klCharX`

private theorem klCharX_isSimplicial : IsSimplicialComplex klCharX := by
  intro τ σ hτ hστ
  refine ⟨Finset.Subset.trans hστ hτ.1, ?_, ?_⟩
  · exact fun h1 ↦ hτ.2.1 (Finset.Subset.trans h1 hστ)
  · exact fun h2 ↦ hτ.2.2 (Finset.Subset.trans h2 hστ)

-- Lemma 3: top-dimensional face structure of `klCharX`

private theorem charX_card_le_six {η : Finset (Fin 10)} (hη : η ∈ klCharX) :
    η.card ≤ 6 := by
  have hW : η ⊆ klW := hη.1
  have hle : η.card ≤ 7 := (Finset.card_le_card hW).trans_eq klW_card
  by_contra hgt
  have hge : klW.card ≤ η.card := by
    rw [klW_card]
    omega
  have heq : η = klW := Finset.eq_of_subset_of_card_le hW hge
  have hM1 : klM1 ⊆ η := heq ▸ klM1_sub_klW
  exact hη.2.1 hM1

private theorem charX_eq_omega_of_card_six {η : Finset (Fin 10)}
    (hη : η ∈ klCharX) (hcard : η.card = 6) : η = klOmega := by
  have hW : η ⊆ klW := hη.1
  have hM1 : ¬ klM1 ⊆ η := hη.2.1
  have hM2 : ¬ klM2 ⊆ η := hη.2.2
  by_cases h3 : (3 : Fin 10) ∈ η
  · exfalso
    obtain ⟨a, haM1, haη⟩ := Finset.not_subset.mp hM1
    obtain ⟨b, hbM2, hbη⟩ := Finset.not_subset.mp hM2
    have ha3 : a ≠ 3 := fun h ↦ haη (h ▸ h3)
    have hb3 : b ≠ 3 := fun h ↦ hbη (h ▸ h3)
    have hsub : η ⊆ klW \ {a, b} := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hW hx, fun hxa ↦ haη (hxa ▸ hx), fun hxb ↦ hbη (hxb ▸ hx)⟩
    have hc5 : (klW \ {a, b}).card = 5 := sdiff_klM1_klM2_card a b haM1 ha3 hbM2 hb3
    have hle5 : η.card ≤ 5 := (Finset.card_le_card hsub).trans_eq hc5
    omega
  · have hsub : η ⊆ klOmega := by
      intro x hx
      exact mem_klOmega_of_klW_ne_three x (hW hx) (fun hx3 ↦ h3 (hx3 ▸ hx))
    exact Finset.eq_of_subset_of_card_le hsub (by rw [klOmega_card, hcard])

-- Lemma 4: `Z1`, `Z2`, `ZB`, card = 5, nonemptiness, and Ridge-Partner Property

private theorem klZ1_sub_charX : klZ1 ⊆ klCharX := by
  rintro η ⟨p, hpP, y, hyM2, rfl⟩
  refine ⟨Finset.sdiff_subset, ?_, ?_⟩
  · intro h1
    have hp : p ∈ klW \ {p, y} := h1 (mem_klM1_of_klP p hpP)
    rw [Finset.mem_sdiff, Finset.mem_insert] at hp
    exact hp.2 (Or.inl rfl)
  · intro h2
    have hy : y ∈ klW \ {p, y} := h2 hyM2
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy
    exact hy.2 (Or.inr rfl)

private theorem klZ1_card {η : Finset (Fin 10)} (hη : η ∈ klZ1) : η.card = 5 := by
  rcases hη with ⟨p, hpP, y, hyM2, rfl⟩
  exact sdiff_klP_klM2_card p y hpP hyM2

private theorem klZ2_card {η : Finset (Fin 10)} (hη : η ∈ klZ2) : η.card = 5 := by
  rcases hη with ⟨x, hxM1, q, hqQ, rfl⟩
  exact sdiff_klM1_klQ_card x q hxM1 hqQ

private theorem klZ1_nonempty : (klW \ {4, 3}) ∈ klZ1 :=
  ⟨4, by decide, 3, by decide, rfl⟩

private theorem klZ2_nonempty : (klW \ {3, 5}) ∈ klZ2 :=
  ⟨3, by decide, 5, by decide, rfl⟩

private theorem klZB_sub_klZ1 : klZB ⊆ klZ1 := by
  rintro η ⟨p, hpP, q, hqQ, rfl⟩
  exact ⟨p, hpP, q, mem_klM2_of_klQ q hqQ, rfl⟩

private theorem klZB_sub_klZ2 : klZB ⊆ klZ2 := by
  rintro η ⟨p, hpP, q, hqQ, rfl⟩
  exact ⟨p, mem_klM1_of_klP p hpP, q, hqQ, rfl⟩

private theorem klZ1_sub_of_omega {Y : Set (Finset (Fin 10))}
    (hSimp : IsSimplicialComplex Y) (hOmega : klOmega ∈ Y) (hZB : klZB ⊆ Y) :
    klZ1 ⊆ Y := by
  rintro η ⟨p, hpP, y, hyM2, rfl⟩
  rcases eq_three_or_mem_klQ_of_klM2 y hyM2 with rfl | hyQ
  · exact hSimp hOmega (sdiff_klP_three_sub_klOmega p hpP)
  · exact hZB ⟨p, hpP, y, hyQ, rfl⟩

private theorem klZ2_sub_of_omega {Y : Set (Finset (Fin 10))}
    (hSimp : IsSimplicialComplex Y) (hOmega : klOmega ∈ Y) (hZB : klZB ⊆ Y) :
    klZ2 ⊆ Y := by
  rintro η ⟨x, hxM1, q, hqQ, rfl⟩
  rcases eq_three_or_mem_klP_of_klM1 x hxM1 with rfl | hxP
  · exact hSimp hOmega (sdiff_three_klQ_sub_klOmega q hqQ)
  · exact hZB ⟨x, hxP, q, hqQ, rfl⟩

private theorem klZ1_ridge_partner {τ : Finset (Fin 10)} (hτ : τ ∈ klZ1)
    {v : Fin 10} (hv : v ∈ τ) :
    ∃ τ'' ∈ klZ1, τ'' ≠ τ ∧ τ \ {v} ⊆ τ'' := by
  rcases hτ with ⟨p, hpP, y, hyM2, rfl⟩
  have hv_mem := hv
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv_mem
  rcases hv_mem with ⟨hvW, hvp, hvy⟩
  have hpy : p ≠ y := ne_of_klP_klM2 p y hpP hyM2
  rcases mem_klP_or_klM2_of_klW v hvW with hvP | hvM2
  · refine ⟨klW \ {v, y}, ⟨v, hvP, y, hyM2, rfl⟩, ?_, ?_⟩
    · intro heq
      have hp_in : p ∈ klW \ {v, y} := by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨klM1_sub_klW (mem_klM1_of_klP p hpP), fun h ↦ hvp h.symm, hpy⟩
      rw [heq, Finset.mem_sdiff, Finset.mem_insert] at hp_in
      exact hp_in.2 (Or.inl rfl)
    · intro u hu
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hu
      rcases hu with ⟨hu_in, huv⟩
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu_in ⊢
      exact ⟨hu_in.1, huv, hu_in.2.2⟩
  · refine ⟨klW \ {p, v}, ⟨p, hpP, v, hvM2, rfl⟩, ?_, ?_⟩
    · intro heq
      have hy_in : y ∈ klW \ {p, v} := by
        have hyW : y ∈ klW := by
          have : klM2 ⊆ klW := by decide
          exact this hyM2
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hyW, hpy.symm, fun h ↦ hvy h.symm⟩
      rw [heq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy_in
      exact hy_in.2 (Or.inr rfl)
    · intro u hu
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hu
      rcases hu with ⟨hu_in, huv⟩
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu_in ⊢
      exact ⟨hu_in.1, hu_in.2.1, huv⟩

private theorem klZ2_ridge_partner {τ : Finset (Fin 10)} (hτ : τ ∈ klZ2)
    {v : Fin 10} (hv : v ∈ τ) :
    ∃ τ'' ∈ klZ2, τ'' ≠ τ ∧ τ \ {v} ⊆ τ'' := by
  rcases hτ with ⟨x, hxM1, q, hqQ, rfl⟩
  have hv_mem := hv
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv_mem
  rcases hv_mem with ⟨hvW, hvx, hvq⟩
  have hxq : x ≠ q := ne_of_klM1_klQ x q hxM1 hqQ
  rcases mem_klM1_or_klQ_of_klW v hvW with hvM1 | hvQ
  · refine ⟨klW \ {v, q}, ⟨v, hvM1, q, hqQ, rfl⟩, ?_, ?_⟩
    · intro heq
      have hx_in : x ∈ klW \ {v, q} := by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨klM1_sub_klW hxM1, fun h ↦ hvx h.symm, hxq⟩
      rw [heq, Finset.mem_sdiff, Finset.mem_insert] at hx_in
      exact hx_in.2 (Or.inl rfl)
    · intro u hu
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hu
      rcases hu with ⟨hu_in, huv⟩
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu_in ⊢
      exact ⟨hu_in.1, huv, hu_in.2.2⟩
  · refine ⟨klW \ {x, v}, ⟨x, hxM1, v, hvQ, rfl⟩, ?_, ?_⟩
    · intro heq
      have hq_in : q ∈ klW \ {x, v} := by
        have hqW : q ∈ klW := by
          have : klQ ⊆ klW := by decide
          exact this hqQ
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hqW, hxq.symm, fun h ↦ hvq h.symm⟩
      rw [heq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hq_in
      exact hq_in.2 (Or.inr rfl)
    · intro u hu
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hu
      rcases hu with ⟨hu_in, huv⟩
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu_in ⊢
      exact ⟨hu_in.1, hu_in.2.1, huv⟩

-- Lemma 5: Maximal face extension and preservation of invariant `klPhi` under `ElemDCollapse 4`

private theorem exists_maximalFace_aux {Y : Set (Finset (Fin 10))} (hYX : Y ⊆ klCharX) :
    ∀ (fuel : ℕ) (η : Finset (Fin 10)),
      η ∈ Y → 6 - η.card ≤ fuel → ∃ τ', IsMaximalFace Y τ' ∧ η ⊆ τ'
  | 0, η, hη, hfuel => by
      refine ⟨η, ⟨hη, fun ξ hξ hηξ ↦ ?_⟩, Finset.Subset.refl η⟩
      have hξ6 : ξ.card ≤ 6 := charX_card_le_six (hYX hξ)
      exact (Finset.eq_of_subset_of_card_le hηξ (by omega)).symm
  | fuel + 1, η, hη, hfuel => by
      by_cases hmax : IsMaximalFace Y η
      · exact ⟨η, hmax, Finset.Subset.refl η⟩
      · have hex : ∃ ξ, ξ ∈ Y ∧ η ⊆ ξ ∧ ξ ≠ η := by
          by_contra hall
          apply hmax
          refine ⟨hη, fun ξ hξY hηξ ↦ ?_⟩
          by_contra hne
          exact hall ⟨ξ, hξY, hηξ, hne⟩
        obtain ⟨ξ, hξY, hηξ, hne⟩ := hex
        have hssub : η ⊂ ξ := Finset.ssubset_iff_subset_ne.mpr ⟨hηξ, hne.symm⟩
        have hlt : η.card < ξ.card := Finset.card_lt_card hssub
        have hξ6 : ξ.card ≤ 6 := charX_card_le_six (hYX hξY)
        obtain ⟨τ', hτ'max, hξτ'⟩ := exists_maximalFace_aux hYX fuel ξ hξY (by omega)
        exact ⟨τ', hτ'max, Finset.Subset.trans hηξ hξτ'⟩

private theorem exists_maximalFace {Y : Set (Finset (Fin 10))} (hYX : Y ⊆ klCharX)
    {η : Finset (Fin 10)} (hη : η ∈ Y) :
    ∃ τ', IsMaximalFace Y τ' ∧ η ⊆ τ' :=
  exists_maximalFace_aux hYX (6 - η.card) η hη (Nat.le_refl _)

private def klPhi (Y : Set (Finset (Fin 10))) : Prop :=
  IsSimplicialComplex Y ∧ Y ⊆ klCharX ∧ (klZ1 ⊆ Y ∨ klZ2 ⊆ Y)

private theorem preserve_Z_of_card_le_four {Y : Set (Finset (Fin 10))} {σ τ : Finset (Fin 10)}
    {Z : Set (Finset (Fin 10))} (hZ5 : ∀ η ∈ Z, η.card = 5) (hZY : Z ⊆ Y) (hτ4 : τ.card ≤ 4) :
    Z ⊆ {η ∈ Y | ¬ (σ ⊆ η ∧ η ⊆ τ)} := by
  intro η hηZ
  refine ⟨hZY hηZ, ?_⟩
  rintro ⟨_, hητ⟩
  have h5 : η.card = 5 := hZ5 η hηZ
  have hle : η.card ≤ τ.card := Finset.card_le_card hητ
  omega

private theorem preserve_Z_of_card_eq_five {Y : Set (Finset (Fin 10))} (hYX : Y ⊆ klCharX)
    {σ τ : Finset (Fin 10)} (hFree : IsFreeFaceIn Y σ τ) (hσ4 : σ.card ≤ 4) (hτ5 : τ.card = 5)
    {Z : Set (Finset (Fin 10))} (hZ5 : ∀ η ∈ Z, η.card = 5)
    (hPartner : ∀ η ∈ Z, ∀ v ∈ η, ∃ τ'' ∈ Z, τ'' ≠ η ∧ η \ {v} ⊆ τ'') (hZY : Z ⊆ Y) :
    Z ⊆ {η ∈ Y | ¬ (σ ⊆ η ∧ η ⊆ τ)} := by
  intro η hηZ
  refine ⟨hZY hηZ, ?_⟩
  rintro ⟨_, hητ⟩
  have hη5 : η.card = 5 := hZ5 η hηZ
  have hη_eq_τ : η = τ := Finset.eq_of_subset_of_card_le hητ (by omega)
  have hτZ : τ ∈ Z := hη_eq_τ ▸ hηZ
  have hnot_τσ : ¬ τ ⊆ σ := by
    intro hτσ
    have hle : τ.card ≤ σ.card := Finset.card_le_card hτσ
    omega
  obtain ⟨v, hvτ, hvσ⟩ := Finset.not_subset.mp hnot_τσ
  obtain ⟨τ'', hτ''Z, hne, hridge⟩ := hPartner τ hτZ v hvτ
  have hσ_ridge : σ ⊆ τ \ {v} := by
    intro u hu
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨hFree.2.2.1 hu, fun huv ↦ hvσ (huv ▸ hu)⟩
  have hσ_τ'' : σ ⊆ τ'' := Finset.Subset.trans hσ_ridge hridge
  obtain ⟨τ', hτ'Max, hτ''_τ'⟩ := exists_maximalFace hYX (hZY hτ''Z)
  have hτ'_eq_τ : τ' = τ := hFree.2.2.2 hτ'Max (Finset.Subset.trans hσ_τ'' hτ''_τ')
  have hτ''_sub_τ : τ'' ⊆ τ := hτ'_eq_τ ▸ hτ''_τ'
  have hτ''5 : τ''.card = 5 := hZ5 τ'' hτ''Z
  have hτ''_eq_τ : τ'' = τ := Finset.eq_of_subset_of_card_le hτ''_sub_τ (by omega)
  exact hne hτ''_eq_τ

private theorem klPhi_step {Y Y' : Set (Finset (Fin 10))}
    (hPhi : klPhi Y) (hCol : ElemDCollapse 4 Y Y') : klPhi Y' := by
  rcases hPhi with ⟨hSimp, hYX, hZ⟩
  rcases hCol with ⟨σ, τ, hFree, hσ4, rfl⟩
  have hSubX : {η ∈ Y | ¬ (σ ⊆ η ∧ η ⊆ τ)} ⊆ klCharX := fun _ hη ↦ hYX hη.1
  have hSimp' : IsSimplicialComplex {η ∈ Y | ¬ (σ ⊆ η ∧ η ⊆ τ)} := by
    intro η α hη hαη
    refine ⟨hSimp hη.1 hαη, ?_⟩
    rintro ⟨hσα, _⟩
    have hση : σ ⊆ η := Finset.Subset.trans hσα hαη
    obtain ⟨τ', hτ'Max, hητ'⟩ := exists_maximalFace hYX hη.1
    have hτ'_eq : τ' = τ := hFree.2.2.2 hτ'Max (Finset.Subset.trans hση hητ')
    exact hη.2 ⟨hση, hτ'_eq ▸ hητ'⟩
  refine ⟨hSimp', hSubX, ?_⟩
  have hτ6 : τ.card ≤ 6 := charX_card_le_six (hYX hFree.2.1.1)
  by_cases hτ4 : τ.card ≤ 4
  · rcases hZ with hZ1 | hZ2
    · exact Or.inl (preserve_Z_of_card_le_four (fun _ h ↦ klZ1_card h) hZ1 hτ4)
    · exact Or.inr (preserve_Z_of_card_le_four (fun _ h ↦ klZ2_card h) hZ2 hτ4)
  · by_cases hτ5 : τ.card = 5
    · rcases hZ with hZ1 | hZ2
      · exact Or.inl (preserve_Z_of_card_eq_five hYX hFree hσ4 hτ5
          (fun _ h ↦ klZ1_card h) (fun _ h _ hv ↦ klZ1_ridge_partner h hv) hZ1)
      · exact Or.inr (preserve_Z_of_card_eq_five hYX hFree hσ4 hτ5
          (fun _ h ↦ klZ2_card h) (fun _ h _ hv ↦ klZ2_ridge_partner h hv) hZ2)
    · have hτeq6 : τ.card = 6 := by omega
      have hτ_omega : τ = klOmega := charX_eq_omega_of_card_six (hYX hFree.2.1.1) hτeq6
      have hOmegaY : klOmega ∈ Y := hτ_omega ▸ hFree.2.1.1
      have hZBY : klZB ⊆ Y := by
        rcases hZ with hZ1 | hZ2
        · exact Set.Subset.trans klZB_sub_klZ1 hZ1
        · exact Set.Subset.trans klZB_sub_klZ2 hZ2
      have hZ1Y : klZ1 ⊆ Y := klZ1_sub_of_omega hSimp hOmegaY hZBY
      have hZ2Y : klZ2 ⊆ Y := klZ2_sub_of_omega hSimp hOmegaY hZBY
      have hPQ : klP ⊆ σ ∨ klQ ⊆ σ := by
        by_contra hnotPQ
        rw [not_or] at hnotPQ
        obtain ⟨p, hpP, hpσ⟩ := Finset.not_subset.mp hnotPQ.1
        obtain ⟨q, hqQ, hqσ⟩ := Finset.not_subset.mp hnotPQ.2
        let η : Finset (Fin 10) := klW \ {p, q}
        have hηY : η ∈ Y := hZBY ⟨p, hpP, q, hqQ, rfl⟩
        have hση : σ ⊆ η := by
          intro u hu
          have huOmega : u ∈ klOmega := hτ_omega ▸ hFree.2.2.1 hu
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨klOmega_sub_klW huOmega, fun hup ↦ hpσ (hup ▸ hu), fun huq ↦ hqσ (huq ▸ hu)⟩
        have h3η : (3 : Fin 10) ∈ η := three_mem_sdiff_klP_klQ p q hpP hqQ
        have hη5 : η.card = 5 := sdiff_klP_klQ_card p q hpP hqQ
        have hMax_η : IsMaximalFace Y η := by
          refine ⟨hηY, fun ξ hξY hηξ ↦ ?_⟩
          have hξ6 : ξ.card ≤ 6 := charX_card_le_six (hYX hξY)
          have h5ξ : 5 ≤ ξ.card := hη5 ▸ Finset.card_le_card hηξ
          by_cases hξeq6 : ξ.card = 6
          · exfalso
            have hξ_omega : ξ = klOmega := charX_eq_omega_of_card_six (hYX hξY) hξeq6
            exact three_not_mem_klOmega (hξ_omega ▸ hηξ h3η)
          · exact Finset.eq_of_subset_of_card_le hηξ (by omega) |>.symm
        have hη_eq_τ : η = τ := hFree.2.2.2 hMax_η hση
        exact three_not_mem_klOmega ((hη_eq_τ.trans hτ_omega) ▸ h3η)
      rcases hPQ with hPσ | hQσ
      · left
        rintro η hηZ1
        have hηY : η ∈ Y := hZ1Y hηZ1
        rcases hηZ1 with ⟨p, hpP, y, _, rfl⟩
        refine ⟨hηY, ?_⟩
        rintro ⟨hση, _⟩
        have hp_in : p ∈ klW \ {p, y} := hση (hPσ hpP)
        rw [Finset.mem_sdiff, Finset.mem_insert] at hp_in
        exact hp_in.2 (Or.inl rfl)
      · right
        rintro η hηZ2
        have hηY : η ∈ Y := hZ2Y hηZ2
        rcases hηZ2 with ⟨x, _, q, hqQ, rfl⟩
        refine ⟨hηY, ?_⟩
        rintro ⟨hση, _⟩
        have hq_in : q ∈ klW \ {x, q} := hση (hQσ hqQ)
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hq_in
        exact hq_in.2 (Or.inr rfl)

/-- Non-`4`-collapsibility of the link complex `X = {σ ⊆ W | M₁ ⊈ σ ∧ M₂ ⊈ σ}` on `Fin 10`
(`PROOF.md`, Lemmas 3–5 and Theorem 1). -/
theorem kl_not_collapsible_four :
    ¬ IsDCollapsible 4
      {σ : Finset (Fin 10) |
        σ ⊆ ({3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) ∧
          ¬ ({3, 4, 6, 9} : Finset (Fin 10)) ⊆ σ ∧
          ¬ ({3, 5, 7, 8} : Finset (Fin 10)) ⊆ σ} := by
  rintro ⟨k, seq, h0, hk, hstep⟩
  have hPhi0 : klPhi klCharX := ⟨klCharX_isSimplicial, Set.Subset.refl _, Or.inl klZ1_sub_charX⟩
  have hInv : ∀ i : ℕ, i ≤ k → klPhi (seq i) := by
    intro i
    induction i with
    | zero =>
        intro _
        rw [h0]
        exact hPhi0
    | succ j ih =>
        intro hj
        exact klPhi_step (ih (Nat.le_of_succ_le hj)) (hstep j (Nat.lt_of_succ_le hj))
  have hPhik : klPhi ∅ := by
    simpa [hk] using hInv k (Nat.le_refl k)
  rcases hPhik.2.2 with hZ1 | hZ2
  · exact hZ1 klZ1_nonempty
  · exact hZ2 klZ2_nonempty

end KimLew1912

end
