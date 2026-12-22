import HigherReconstruction.HHBCAnchorPath

/-! A change between +d and −d changes each actual homogeneous mark;
it is not the identity on odd cohomology. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Frame
open BarTriangular BarCoderivation BarVariation BarDesuspension HHBarMap COS
universe u
variable {k : Type u} [Field k]

def degreeSign (n : ℤ) (V : Type u) [AddCommGroup V] [Module k V] : V ≃ₗ[k] V where
  toFun v := koszulSign k n • v
  invFun v := koszulSign k n • v
  left_inv := sign_smul_involutive (k:=k) n
  right_inv := sign_smul_involutive (k:=k) n
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

def signH (X : Live k) : (Π₀ n : ℤ, COS.H X.val n) ≃ₗ[k] (Π₀ n : ℤ, COS.H X.val n) :=
  DFinsupp.mapRange.linearEquiv (fun n => degreeSign (k:=k) n (COS.H X.val n))

theorem signH_apply (X : Live k) (a : Π₀ n : ℤ, COS.H X.val n) (n : ℤ) :
    signH X a n = koszulSign k n • a n := rfl

theorem signH_single (X : Live k) (n : ℤ) (z : COS.H X.val n) :
    signH X (DFinsupp.single n z) = DFinsupp.single n (koszulSign k n • z) := by
  apply DFinsupp.ext
  intro j
  rw [signH_apply]
  by_cases h : j = n
  · subst j
    rw [DFinsupp.single_eq_same,DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne h,DFinsupp.single_eq_of_ne h,smul_zero]

theorem signH_inverse (X : Live k) : (signH X).symm = signH X := by
  apply LinearEquiv.ext
  intro a
  apply (signH X).injective
  rw [LinearEquiv.apply_symm_apply]
  apply DFinsupp.ext
  intro n
  rw [signH_apply,signH_apply,sign_smul_involutive]

def conjugate {X : Live k} (Q : Frame X) : Frame X :=
  {Q with mark := Q.mark.trans (signH X)}

#print axioms degreeSign
#print axioms signH
#print axioms signH_apply
#print axioms signH_single
#print axioms signH_inverse
#print axioms conjugate
end HigherReconstruction.HHPrimitive.Anchor.Frame
end
