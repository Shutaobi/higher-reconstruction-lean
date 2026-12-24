import HigherReconstruction.PaperJoins.Sec033ActualRelativeCompleteCurvatureAndLocusEquivalence
import HigherReconstruction.PaperJoins.Sec033ActualSelectedRelativeNativeMCMap
import HigherReconstruction.PaperJoins.Sec033ActualRelativeNativeStrictInclusionLiteralMaps
import HigherReconstruction.PaperJoins.Sec033ActualRelativeFixedInclusionQuasiAllTails
import HigherReconstruction.PaperJoins.Sec033ActualRelativeNativeSourcePointsArcsToOriginalStep
import HigherReconstruction.PaperJoins.Sec033ActualRelativeNativeTargetPointsArcOfOriginalInterval
import HigherReconstruction.PaperJoins.Sec031ActualNativeDRRecognitionExternalPiZeroOnly

/-! Precisely the two relative instances of the named DR 2015/Theorem
2.2 input. The source and target are the already constructed genuine
complete relative MC simplicial loci, with their actual restricted
operations and maps. The only imported assertion is injectivity of
components under the actual relative positive-tail quasi condition.
No absolute component reflection or arbitrary model is an input. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed LinearRoof
open NativeOddPhysicalRows31
open HigherReconstruction.DiagonalTower (Quasi)
open DR.Simplicial
open scoped Classical
variable {k I K : Type} [Field K] [LinearOrder K] [Field k] [CharZero k] [DecidableEq I] [Fintype I]
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

structure ActualRelativeNativeDRPiZeroInput33
    (k I K : Type) [Field k] [CharZero k] [DecidableEq I] [Fintype I] [Field K] [LinearOrder K] : Prop where
  inclusion : ∀ (P : Palette k I) (W : ℕ),
    (∀ r:ℤ,1≤r → Quasi (actualRelativeFixedInclusionChain33 P (W:ℤ) r)) →
    Function.Injective (actualSimplicialComponents31 (actualRelativeInclusionMCMap33 P (W:ℤ)))
  selected : ∀ (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (W : ℕ) (hw : 1<W)
    (hs : Swap ((Cubic.selected A o P).flow hw)) (hc : Core ((Cubic.selected A o P).flow hw) o),
    (∀ r:ℤ,∀ hr:1≤r,Quasi (actualRelativeFirstEvenChain33 A o P hw hr)) →
    Function.Injective (actualSimplicialComponents31 (actualSelectedRelativeNativeMCMap33 A o P hw hs hc))

theorem actualRelativeComponentReflect33 {S T : SetData} (f : Map S T)
    (hi : Function.Injective (actualSimplicialComponents31 f)) {x y : S.obj 0}
    (h : (actualArcSketch31 T).Linked (f.app 0 x) (f.app 0 y)) :
    (actualArcSketch31 S).Linked x y := by
  have e : actualSimplicialComponents31 f (Quotient.mk _ x)=
      actualSimplicialComponents31 f (Quotient.mk _ y) := Quotient.sound h
  exact Quotient.exact (hi e)

variable {W : ℕ} (o : Weight.Labels I)

theorem actualRelativeSourceLinkedReflect33
    {u v : (actualRelativeSourceWindows33 (k:=k) o W).imageLocus33.obj 0}
    (h : (actualArcSketch31 (actualRelativeSourceWindows33 (k:=k) o W).imageLocus33).Linked u v) :
    Weight.RelativeConnected33 o W ((relativeSourcePoints33 (k:=k) (W:=W) o).symm u).val.val
      ((relativeSourcePoints33 (k:=k) (W:=W) o).symm v).val.val := by
  induction h with
  | rel a b e =>
    obtain ⟨edge⟩ := e
    have L : (actualRelativeSourceWindows33 (k:=k) o W).imageLocus33.Arc
        (relativeSourcePoints33 (k:=k) (W:=W) o ((relativeSourcePoints33 (k:=k) (W:=W) o).symm a))
        (relativeSourcePoints33 (k:=k) (W:=W) o ((relativeSourcePoints33 (k:=k) (W:=W) o).symm b)) := by
      simpa only [Equiv.apply_symm_apply] using edge
    exact .rel _ _ (relativeNativeSourceArcStep33 o _ _ L)
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih jh => exact .trans _ _ _ ih jh

theorem actualRelativeSelectedReflect33
    (dr : ActualRelativeNativeDRPiZeroInput33 k I K)
    (A : Star.Analytic K k) (P : Palette k I) (hw : 1<W)
    (hs : Swap ((Cubic.selected A o P).flow hw)) (hc : Core ((Cubic.selected A o P).flow hw) o)
    (u v : RelativeSourceVert33 (W:=W) (k:=k) o)
    (path : (actualArcSketch31 (actualRelativeTargetWindows33 P .even (W:ℤ)).imageLocus33).Linked
      ((actualSelectedRelativeNativeMCMap33 A o P hw hs hc).app 0 (relativeSourcePoints33 (k:=k) (W:=W) o u))
      ((actualSelectedRelativeNativeMCMap33 A o P hw hs hc).app 0 (relativeSourcePoints33 (k:=k) (W:=W) o v))) :
    Weight.RelativeConnected33 o W u.val.val v.val.val := by
  have q := actualRelativeComponentReflect33 (actualSelectedRelativeNativeMCMap33 A o P hw hs hc)
    (dr.selected A o P W hw hs hc (fun r hr=>actualRelativeFirstEvenQuasi33 A o P hw hr)) path
  simpa only [Equiv.symm_apply_apply] using actualRelativeSourceLinkedReflect33 o q

#print axioms ActualRelativeNativeDRPiZeroInput33
#print axioms actualRelativeComponentReflect33
#print axioms actualRelativeSourceLinkedReflect33
#print axioms actualRelativeSelectedReflect33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
