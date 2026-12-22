import HigherReconstruction.FDQuotient
import Mathlib.Algebra.Module.LinearMap.End

/-! # The scalar and quotient maps of the original pre-deletion End cut

The two multiplications are in the actual endomorphism ring before
passing to the module quotient. No ring structure is imposed on that
successive quotient. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

open FiniteQuotient.Recognition.Periodic

universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)

theorem originalEnd_regularCut_left (x : R) (l : List R) (h : Depth.Weak Γ (x :: l))
    (g : Γ) :
    (Depth.cut x l h).i ((Depth.part l Γ).mkQ g) =
      (Depth.part l Γ).mkQ (algebraMap R Γ x * g) := by
  calc
    _ = x • (Depth.part l Γ).mkQ g := (Depth.cut x l h).mul _
    _ = (Depth.part l Γ).mkQ (x • g) := ((Depth.part l Γ).mkQ.map_smul x g).symm
    _ = (Depth.part l Γ).mkQ (algebraMap R Γ x * g) :=
      congrArg (fun z : Γ => (Depth.part l Γ).mkQ z) (Algebra.smul_def x g)

theorem originalEnd_regularCut_right (x : R) (l : List R) (h : Depth.Weak Γ (x :: l))
    (g : Γ) :
    (Depth.cut x l h).i ((Depth.part l Γ).mkQ g) =
      (Depth.part l Γ).mkQ (g * algebraMap R Γ x) :=
  (originalEnd_regularCut_left x l h g).trans
    (congrArg (fun z : Γ => (Depth.part l Γ).mkQ z) (Algebra.commutes x g))

theorem originalEnd_regularCut_quotient (x : R) (l : List R) (h : Depth.Weak Γ (x :: l))
    (g : Γ) :
    (Depth.cut x l h).p ((Depth.part l Γ).mkQ g) =
      (Depth.part (x :: l) Γ).mkQ g := rfl

#print axioms originalEnd_regularCut_left
#print axioms originalEnd_regularCut_right
#print axioms originalEnd_regularCut_quotient
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
end
