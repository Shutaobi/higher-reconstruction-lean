import HigherReconstruction.PeifferActualNodeBoothRightECut31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! The actual right-e cut of eΛ is a bounded projective stalk in the
existing first localization. The regular column Λe is not replaced by it
and this statement does not kill Λe or other projectives over Λ. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open Characteristic.K.HExt.Polar.BRTV
open SYStalk BoundedCoh
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

def actualNodeBoothRightECutCoh31 : Coh (ground k).R where
  M := ActualNodeBoothRightECut31 k
  finite := actualNodeBoothRightECut_finite31 k

def actualNodeBoothRightECutStalk31 : BoundedCoh (ground k).R :=
  StalkBounded.object (actualNodeBoothRightECutCoh31 k)

theorem actualNodeBoothRightECutStalk_projective31 :
    NativeBoundedProjective31 (actualNodeBoothRightECutStalk31 k) := by
  intro i
  by_cases hi : i = 0
  · subst i
    exact actualNodeBoothRightECut_projective31 k
  · let V := (actualNodeBoothRightECutStalk31 k).cochain.X i
    letI : Subsingleton V :=
      StalkComplex.nonzero_degree_trivial (actualNodeBoothRightECutCoh31 k) i hi
    exact Module.Projective.of_split
      (0 : V →ₗ[(ground k).R] (ground k).R) (0 : (ground k).R →ₗ[(ground k).R] V)
      (LinearMap.ext fun _ => Subsingleton.elim _ _)

theorem actualNodeBoothRightECutStalk_perfect31 :
    nativePerfectK31 (ground k).R (actualNodeBoothRightECutStalk31 k) :=
  nativePerfectK31_of_projective (actualNodeBoothRightECutStalk_projective31 k)

#print axioms actualNodeBoothRightECutStalk_projective31
#print axioms actualNodeBoothRightECutStalk_perfect31
end HigherReconstruction.ResidueDual.Node
