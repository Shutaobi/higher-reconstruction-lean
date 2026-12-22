import HigherReconstruction.DiagonalBRTVActualKoszulHomRegrade31
import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31

/-! The actual degree-q maps in the original strict affine Cohs
model: inside the native Hom carrier, take the kernel of
gε_A − (−1)^q ε_B g. Both summands retain their genuine degree. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A B : KoszulBounded31 F) (q : ℤ)

def actualKoszulHomPreH31 :
    Homogeneous A.base B.base q →ₗ[P k I] Homogeneous A.base B.base (q+(-1)) where
  toFun f := regrade (show (-1)+q=q+(-1) by omega) (compose f A.action.h)
  map_add' f g := by
    change regrade (show (-1)+q=q+(-1) by omega) (compose (f+g) A.action.h) =
      regrade (show (-1)+q=q+(-1) by omega) (compose f A.action.h) +
      regrade (show (-1)+q=q+(-1) by omega) (compose g A.action.h)
    rw [BoundedCoh.comp_add_left,actualRegrade_add31]
  map_smul' a f := by
    change regrade (show (-1)+q=q+(-1) by omega) (compose (a • f) A.action.h) =
      a • regrade (show (-1)+q=q+(-1) by omega) (compose f A.action.h)
    rw [BoundedCoh.comp_smul_left,actualRegrade_smul31]

def actualKoszulHomPostH31 :
    Homogeneous A.base B.base q →ₗ[P k I] Homogeneous A.base B.base (q+(-1)) where
  toFun f := compose B.action.h f
  map_add' f g := BoundedCoh.comp_add_right B.action.h f g
  map_smul' a f := BoundedCoh.comp_smul_right a B.action.h f

def actualKoszulHomComm31 :
    Homogeneous A.base B.base q →ₗ[P k I] Homogeneous A.base B.base (q+(-1)) :=
  actualKoszulHomPreH31 A B q - degreeSign (P k I) q • actualKoszulHomPostH31 A B q

def actualKoszulCohsHom31 : Submodule (P k I) (Homogeneous A.base B.base q) :=
  LinearMap.ker (actualKoszulHomComm31 A B q)

theorem actualKoszulCohsHom_mem31 (f : Homogeneous A.base B.base q) :
    f ∈ actualKoszulCohsHom31 A B q ↔
      regrade (show (-1)+q=q+(-1) by omega) (compose f A.action.h) =
        degreeSign (P k I) q • compose B.action.h f := by
  change regrade (show (-1)+q=q+(-1) by omega) (compose f A.action.h) -
      degreeSign (P k I) q • compose B.action.h f = 0 ↔ _
  exact sub_eq_zero

#print axioms actualKoszulHomPreH31
#print axioms actualKoszulHomPostH31
#print axioms actualKoszulHomComm31
#print axioms actualKoszulCohsHom_mem31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
