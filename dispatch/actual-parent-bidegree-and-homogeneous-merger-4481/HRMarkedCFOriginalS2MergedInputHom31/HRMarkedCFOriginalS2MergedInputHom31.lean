import HigherReconstruction.HRMarkedCFOriginalS2MergedInput31
import HigherReconstruction.HRMarkedCFActualFactorTargetDegree31

/-! The same original inputs are regrouped with their actual
homogeneous bidegrees, at both inside and surviving outside labels. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)

theorem cfOriginalS2MergedInput_hom31
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I) (y : Inputs (CFOriginalS2OuterVertex31 F) k I)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair)
    (hx : ∀ v, Angle.Hom (x v) (d v)) (hy : ∀ v, Angle.Hom (y v) (e v)) (v : Vertex b m) :
    Angle.Hom (cfOriginalS2MergedInput31 F L x y v) (cfOriginalS2MergedInput31 F L d e v) := by
  by_cases hi : inside F.aerials F.grounds v
  · simp only [cfOriginalS2MergedInput31,dif_pos hi]
    exact hx _
  · simp only [cfOriginalS2MergedInput31,dif_neg hi]
    exact hy _

#print axioms cfOriginalS2MergedInput_hom31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
