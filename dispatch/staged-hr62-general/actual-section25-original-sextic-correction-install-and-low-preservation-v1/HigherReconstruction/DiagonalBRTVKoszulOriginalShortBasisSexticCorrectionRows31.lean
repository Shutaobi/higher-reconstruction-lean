import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticObstructionCochain31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCoordinateLetters31

/-! The two original SDR rows for the same native sextic obstruction.
There is no vanishing condition on its differential in these
definitions, and the literal Koszul degree is kept in the native put. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
variable (a d e f y z : Sigma (J I))
local notation "w₆" => ([a,d,e,f,y,z] : List (Sigma (J I)))
local notation "n₆" => (degree g w₆+1)
local notation "o₆" => (originalShortBasisSexticObstructionCochain31 A a d e f y z)

def originalShortF6BasisCochain31 : (Z).c.X n₆ := -(A.t n₆ o₆)

def originalShortM6BasisRow31 : Letters k (Sigma (J I)) :=
  koszulCoordinateLetters31 (n₆+1) (A.p (n₆+1) o₆)

def originalShortBasisSexticNativeRow31 : (X).T :=
  Assemble.put Z n₆ (originalShortF6BasisCochain31 A a d e f y z)

theorem originalShortM6BasisRow_grade31 (c : Sigma (J I))
    (h : c ∈ (originalShortM6BasisRow31 A a d e f y z).support) : g c = n₆ := by
  have e : c.1 = n₆+1 :=
    koszulCoordinateLetters_support31 (n₆+1) (A.p (n₆+1) o₆) c h
  change c.1-1 = n₆
  omega

theorem originalShortBasisSexticNativeRow_weight31 :
    originalShortBasisSexticNativeRow31 A a d e f y z ∈ (X).W n₆ :=
  ⟨originalShortF6BasisCochain31 A a d e f y z, rfl⟩

#print axioms originalShortF6BasisCochain31
#print axioms originalShortM6BasisRow31
#print axioms originalShortBasisSexticNativeRow31
#print axioms originalShortM6BasisRow_grade31
#print axioms originalShortBasisSexticNativeRow_weight31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
