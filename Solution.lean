module

public import Defs
public import WitnessLink
public import CollapseObstruction

@[expose] public section

namespace KimLew1912

/-- Conjecture 8.1 of Kim and Lew (`arXiv:1912.12605v1`, Section 8, p. 31) is false, refuted by the
10-vertex 3-regular graph `witnessG` at `n = 4, Δ = 3` (`C(lk(I_4(witnessG), {0, 1, 2})) = 5 > 4`). -/
def answer : Bool := false

/-- Main target: disproof of `LinkCollapsibilityConjecture` (`answer = false`). -/
theorem main_target :
    if answer then LinkCollapsibilityConjecture else ¬ LinkCollapsibilityConjecture := by
  change ¬ LinkCollapsibilityConjecture
  intro hConj
  rcases kl_witness_link with ⟨hdeg, hind, hcard, hlink⟩
  have hcol :
      IsDCollapsible (((4 - 1) * 3) / 2)
        (simplicialLink (indepBoundedComplex witnessG 4) ({0, 1, 2} : Finset (Fin 10))) :=
    hConj 10 3 4 witnessG ({0, 1, 2} : Finset (Fin 10)) (Nat.le_add_left 1 3) hdeg hind hcard
  rw [hlink] at hcol
  exact kl_not_collapsible_four hcol

end KimLew1912

end
