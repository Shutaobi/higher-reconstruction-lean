import HigherReconstruction.HRMarkedCFOriginalS2ParentFinalInside31
import HigherReconstruction.HRMarkedCFOriginalS2ExpandedVertexOrder31

/-! On the actual ordered substituted block, the product of the
parent's vertex values is the unsigned coefficient of the exact
assigned Laurent path on the inner factor. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)

theorem cfOriginalS2ParentClusterProduct31 (P : Palette k I)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I)
    (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I)
    (y : Inputs (CFOriginalS2OuterVertex31 F) k I) :
    let e := (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm
    let rs := cfOriginalS2OutsideMarkColours31 F L h co
    let p := (cfOriginalS2OutsideColourChoicesEquiv31 F L h co).symm u
    ((cfOriginalS2ClusterVertexOrder31 F L).map
      (cfOriginalS2ParentFinalValue31 F L h P ci co u x y)).prod =
        cfActualUnsignedRefillPath31 P rs p
          (cfActualFactorTargetRead31 P (cfActualInnerFactor31 F L h).factor ci x ∘ e) := by
  dsimp only
  rw [cfOriginalS2ClusterVertexOrder31,List.map_ofFn,cfActualUnsignedRefillPath_incoming31]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact cfOriginalS2ParentFinal_inside31 F L h P ci co u x y i

#print axioms cfOriginalS2ParentClusterProduct31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
