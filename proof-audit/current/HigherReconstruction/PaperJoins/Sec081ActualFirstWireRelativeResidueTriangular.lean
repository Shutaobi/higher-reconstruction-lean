import HigherReconstruction.PaperJoins.Sec081ActualFirstWireRelativeResidueFactors
import Mathlib.Tactic.Ring

/-! The same first two original ratio charts: derivative of the
u-chart strict equation in its eliminated A coordinate is H; the
actual old v-coordinate change (B,U,Z) -> (X',U,Y') has determinant
one. The coordinate reads are the very same v-chart down map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal MvPolynomial HigherReconstruction.RelativeJets81
universe u
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
variable (K : Type u) [Field K]

def actualFirstWireRelativeXPrime81 : FirstWireRelativePoly81 K :=
  firstWireRelativeA81 K + firstWireRelativeBase81 K (2 * firstVParamG K)

def actualFirstWireRelativeYPrime81 : FirstWireRelativePoly81 K :=
  firstWireRelativeBase81 K (oldUZ K + oldUV K ^ 2)

theorem originalActualFirstWireRelativeVStrictNewCoords81 :
    actualFirstWireRelativeVStrict81 K =
      actualFirstWireRelativeXPrime81 K * actualFirstWireRelativeYPrime81 K +
        2 * firstWireRelativeBase81 K (firstVParamProduct K) := by
  unfold actualFirstWireRelativeVStrict81 actualFirstWireRelativeXPrime81 actualFirstWireRelativeYPrime81
  rw [map_mul,map_ofNat]

theorem originalActualFirstWireRelativeXPrimeRead81 :
    actualFirstRelativeVDown81 K (actualFirstWireRelativeXPrime81 K) = oldVX K := by
  have hb (b : OldUBase K) : actualFirstRelativeVDown81 K (firstWireRelativeBase81 K b) =
      firstVBaseToOldV K b := DFunLike.congr_fun (relativeVDown_base81 K) b
  unfold actualFirstWireRelativeXPrime81
  rw [map_add,relativeVDown_B81,hb,map_mul,map_ofNat,firstVBase_read_G,originalOldVB,sub_add_cancel]

theorem originalActualFirstWireRelativeYPrimeRead81 :
    actualFirstRelativeVDown81 K (actualFirstWireRelativeYPrime81 K) = oldVY K := by
  have hb (b : OldUBase K) : actualFirstRelativeVDown81 K (firstWireRelativeBase81 K b) =
      firstVBaseToOldV K b := DFunLike.congr_fun (relativeVDown_base81 K) b
  unfold actualFirstWireRelativeYPrime81
  rw [hb,firstVBase_read_Y]

theorem originalActualFirstWireRelativeUStrictDerivA81 :
    partial81 none (actualFirstWireRelativeUStrict81 K) =
      firstWireRelativeBase81 K (oldUH K) := by
  unfold actualFirstWireRelativeUStrict81
  rw [map_add,partial_mul,relativeBase_derivA81,relativeBase_derivA81,
    firstWireRelativeA81,partial_X_self]
  ring

private theorem actualRelativeXPrimeDerivA81 :
    partial81 none (actualFirstWireRelativeXPrime81 K) = 1 := by
  unfold actualFirstWireRelativeXPrime81
  rw [map_add,relativeBase_derivA81,firstWireRelativeA81,partial_X_self,add_zero]

private theorem actualRelativeYPrimeDerivZ81 :
    partial81 (some OldUParam.z) (actualFirstWireRelativeYPrime81 K) = 1 := by
  have e : actualFirstWireRelativeYPrime81 K =
      MvPolynomial.X (some OldUParam.z) + MvPolynomial.X (some OldUParam.v) ^ 2 := by
    simp [actualFirstWireRelativeYPrime81,firstWireRelativeBase81,oldUZ,oldUV]
  rw [e,map_add,pow_two,partial_mul,partial_X_self,
    partial_X_of_ne (by simp : (some OldUParam.v : Option OldUParam) ≠ some OldUParam.z)]
  ring

def actualFirstWireRelativeVTriangularJac81 : FirstWireRelativePoly81 K :=
  let A : Option OldUParam := none
  let U : Option OldUParam := some OldUParam.v
  let Z : Option OldUParam := some OldUParam.z
  let X' := actualFirstWireRelativeXPrime81 K
  let V' := firstWireRelativeRatio81 K
  let Y' := actualFirstWireRelativeYPrime81 K
  partial81 A X' * (partial81 U V' * partial81 Z Y' - partial81 Z V' * partial81 U Y') -
    partial81 U X' * (partial81 A V' * partial81 Z Y' - partial81 Z V' * partial81 A Y') +
    partial81 Z X' * (partial81 A V' * partial81 U Y' - partial81 U V' * partial81 A Y')

theorem originalActualFirstWireRelativeVTriangularJac81 :
    actualFirstWireRelativeVTriangularJac81 K = 1 := by
  unfold actualFirstWireRelativeVTriangularJac81
  dsimp only
  rw [actualRelativeXPrimeDerivA81,actualRelativeYPrimeDerivZ81,
    actualFirstWireRelativeYPrime81,relativeBase_derivA81,
    firstWireRelativeRatio81,partial_X_self,
    partial_X_of_ne (by simp : (some OldUParam.v : Option OldUParam) ≠ some OldUParam.z),
    partial_X_of_ne (by simp : (some OldUParam.v : Option OldUParam) ≠ none)]
  ring

#print axioms originalActualFirstWireRelativeVStrictNewCoords81
#print axioms originalActualFirstWireRelativeXPrimeRead81
#print axioms originalActualFirstWireRelativeYPrimeRead81
#print axioms originalActualFirstWireRelativeUStrictDerivA81
#print axioms originalActualFirstWireRelativeVTriangularJac81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
