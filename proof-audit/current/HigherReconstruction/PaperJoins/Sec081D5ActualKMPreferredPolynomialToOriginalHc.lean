import HigherReconstruction.D5Family
import Mathlib.Tactic.Ring

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
open MvPowerSeries (C X)
variable {K : Type*} [Field K]

-- The leading coefficient in the original five-root series is genuinely one.
private theorem km_elemS_starts_one (bs : List (S K)) :
    ∃ rest, elemS bs = 1 :: rest := by
  induction bs with
  | nil => exact ⟨[], rfl⟩
  | cons b bs ih =>
    obtain ⟨p,hp⟩ := ih
    rw [elemS, hp]
    change ∃ rest, ((1 : S K) + 0) :: _ = 1 :: rest
    rw [add_zero]
    exact ⟨_, rfl⟩

/-- Katz–Morrison §4, displayed preferred D5 equation immediately after (11),
on the SAME arc: delta_(2i) = elementary symmetric polynomial E_c c i
in the squares of its roots; gamma = their product P_c c. -/
def kmPreferredOnOriginalArc22 (c : K) (A B D : S K) : S K :=
  A^2 + B^2*D -
    (D^4 + E_c c 1*D^3 + E_c c 2*D^2 + E_c c 3*D + E_c c 4) +
    2*P_c c*B

/-- The map (X_K,Y_K,Z_K)=(ιX,-Z,-Y) fixes all Cartan coefficients.
It is invertible, and identifies the principal ideals because the unit is -1. -/
theorem kmPreferredOnOriginalArc_is_neg_Hc22 (c ι : K) (hi : ι^2 = -1) :
    kmPreferredOnOriginalArc22 c
      ((C ι : S K) * X V.x) (-(X V.z)) (-(X V.y)) = -H_c c := by
  have he : E_c c 0 = (1 : S K) := by
    obtain ⟨r,hr⟩ := km_elemS_starts_one (roots c)
    simp [E_c, hr, readEntry]
  have hι : (C ι : S K)^2 = -1 := by
    simpa only [map_pow, map_neg, map_one] using
      (congrArg (fun a : K => (C a : S K)) hi)
  have h₂ : (C (2 : K) : S K) = 2 := map_ofNat _ 2
  unfold kmPreferredOnOriginalArc22 H_c G_c
  rw [he, mul_pow, hι, h₂]
  ring

#print axioms kmPreferredOnOriginalArc_is_neg_Hc22
end HigherReconstruction.D5Contact.Formal
end
