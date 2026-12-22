import HigherReconstruction.DiagonalBRTVNativeKoszulBackAction31
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Exact boundary for good lower truncation of a strict K(P,F)-module.
The new bottom term is X^(n+1)/im(dⁿ), not a brutal cut. Its two changed
h/d relations and the actual strict-map readback are proved on the
original modules; a projective resolution theorem is not claimed. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F) (n : ℤ)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

abbrev koszulCutRange31 := LinearMap.range (A.base.cochain.d n)
abbrev koszulCutCarrier31 := A.base.cochain.X (n+1) ⧸ koszulCutRange31 A n

abbrev koszulCutQ31 : A.base.cochain.X (n+1) →ₗ[P k I] koszulCutCarrier31 A n :=
  (koszulCutRange31 A n).mkQ

theorem koszulCutQ_boundary31 (x : A.base.cochain.X n) :
    koszulCutQ31 A n (A.base.cochain.d n x) = 0 := by
  apply LinearMap.mem_ker.mp
  change A.base.cochain.d n x ∈ LinearMap.ker (koszulCutRange31 A n).mkQ
  rw [Submodule.ker_mkQ]
  exact ⟨x,rfl⟩

def koszulCutD31 : koszulCutCarrier31 A n →ₗ[P k I] A.base.cochain.X (n+1+1) :=
  (koszulCutRange31 A n).liftQ (A.base.cochain.d (n+1)) (by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (A.base.cochain.dd n x))

abbrev koszulCutH31 : A.base.cochain.X (n+1+1) →ₗ[P k I] koszulCutCarrier31 A n :=
  (koszulCutQ31 A n).comp (koszulBack31 A (n+1))

theorem koszulCutD_on31 (x : A.base.cochain.X (n+1)) :
    koszulCutD31 A n (koszulCutQ31 A n x) = A.base.cochain.d (n+1) x := rfl

theorem koszulCutD_square31 (z : koszulCutCarrier31 A n) :
    A.base.cochain.d (n+1+1) (koszulCutD31 A n z) = 0 := by
  refine Submodule.Quotient.induction_on (koszulCutRange31 A n) z ?_
  intro x
  exact A.base.cochain.dd (n+1) x

theorem koszulCutH_square31 (z : A.base.cochain.X (n+1+1+1)) :
    koszulCutH31 A n (koszulBack31 A (n+1+1) z) = 0 := by
  change koszulCutQ31 A n (koszulBack31 A (n+1) (koszulBack31 A (n+1+1) z)) = 0
  rw [koszulBack_square31,map_zero]

theorem koszulCut_bottom_curvature31 (z : koszulCutCarrier31 A n) :
    koszulCutH31 A n (koszulCutD31 A n z) = F • z := by
  refine Submodule.Quotient.induction_on (koszulCutRange31 A n) z ?_
  intro x
  change koszulCutQ31 A n (koszulBack31 A (n+1) (A.base.cochain.d (n+1) x)) =
    F • koszulCutQ31 A n x
  have h := congrArg (koszulCutQ31 A n) (koszulBack_d31 A n x)
  rw [map_add,koszulCutQ_boundary31,zero_add,map_smul] at h
  exact h

theorem koszulCut_next_curvature31 (z : A.base.cochain.X (n+1+1)) :
    koszulCutD31 A n (koszulCutH31 A n z) +
      koszulBack31 A (n+1+1) (A.base.cochain.d (n+1+1) z) = F • z :=
  koszulBack_d31 A (n+1) z

variable {A B : KoszulBounded31 F}

def koszulCutMap31 (f : A ⟶ B) : koszulCutCarrier31 A n →ₗ[P k I] koszulCutCarrier31 B n :=
  (koszulCutRange31 A n).mapQ (koszulCutRange31 B n) (f.val.app (n+1)) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f.val.app n x,f.val.comm n x⟩)

theorem koszulCutMap_on31 (f : A ⟶ B) (x : A.base.cochain.X (n+1)) :
    koszulCutMap31 n f (koszulCutQ31 A n x) = koszulCutQ31 B n (f.val.app (n+1) x) := rfl

theorem koszulCutMap_d31 (f : A ⟶ B) (z : koszulCutCarrier31 A n) :
    koszulCutD31 B n (koszulCutMap31 n f z) = f.val.app (n+1+1) (koszulCutD31 A n z) := by
  refine Submodule.Quotient.induction_on (koszulCutRange31 A n) z ?_
  intro x
  exact f.val.comm (n+1) x

theorem koszulCutMap_h31 (f : A ⟶ B) (z : A.base.cochain.X (n+1+1)) :
    koszulCutMap31 n f (koszulCutH31 A n z) =
      koszulCutH31 B n (f.val.app (n+1+1) z) :=
  congrArg (koszulCutQ31 B n) (koszulBack_map31 f (n+1) z)

#print axioms koszulCutD_square31
#print axioms koszulCutH_square31
#print axioms koszulCut_bottom_curvature31
#print axioms koszulCut_next_curvature31
#print axioms koszulCutMap_d31
#print axioms koszulCutMap_h31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
