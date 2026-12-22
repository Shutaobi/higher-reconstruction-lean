import HigherReconstruction.HRMarkedCFOriginalS2ChartColumnTauOrientation31
import HigherReconstruction.HRMarkedCFOriginalS2WeightedParentSum31

/-! The measured chart row sign is constant across the same literal
original outside choice family, so it may be transported through the
original finite sum without replacing any of its coefficients. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped BigOperators Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean) (V : F.Local (K:=K))
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

omit [LinearOrder K] in
theorem cfOriginalS2ChartColumnTauSum_sign31 (C : Local.CFRealFaceActualColumns31 F L h V)
    (P : Palette k I) (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I)
    (hs : Small s) (c : ↥G.arcs → Option I) :
    cfOriginalS2OutsideChoiceSum31 F L h (fun u => cfActualArcFixedColourWeight31 P s d x
      (cfOriginalS2RefilledColouredOrder31 F L h (cfOriginalS2ChartColumnOrd31 F L h V C) u c)) =
      ((Equiv.Perm.sign (Local.cfRealActualRowPermutation31 F L h V C) : ℤ):k) •
        cfOriginalS2OutsideChoiceSum31 F L h (fun u => cfActualArcFixedColourWeight31 P s d x
          (cfOriginalS2RefilledColouredOrder31 F L h (cfOriginalS2GroupedOrd31 F L h) u c)) := by
  unfold cfOriginalS2OutsideChoiceSum31
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  exact cfOriginalS2ChartColumnTau_sign31 F L h V C P s d x hs u c

#print axioms cfOriginalS2ChartColumnTauSum_sign31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
