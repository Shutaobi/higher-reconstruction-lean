import HigherReconstruction.PaperJoins.Sec033ActualRelativeImageLocusAllDimensions
import HigherReconstruction.PaperJoins.Sec033ActualSelectedRelativeNativeAllProfilesMCRange
import HigherReconstruction.HRFormsComposed

/-! The actual native selected nonlinear MC simplicial map restricts to
the relative coefficient image loci in every dimension. This is the
same map on points, not an externally chosen components map. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed LinearRoof
open DR.Simplicial
open scoped TensorProduct Classical
variable {k I K : Type} [Field K] [LinearOrder K] [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {W n : ℕ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

omit [CharZero k] [Fintype I] in
private theorem alignIn_relativeRange33 (a m : ℕ) {p q : ℤ} (eq : p=q)
    (x : (vectors k I W p).Limit (piece k n a))
    (hx : x.val m∈relativeTensorRange33 (k:=k) (B:=towerIn k I W p m) (U:=↥(piece k n a)) (relativeSourceWindow33 (k:=k) (I:=I) W (p+1) m)) :
    (alignIn k I W n a eq x).val m∈relativeTensorRange33 (k:=k) (B:=towerIn k I W q m) (U:=↥(piece k n a))
      (relativeSourceWindow33 (k:=k) (I:=I) W (q+1) m) := by
  subst q
  exact hx

omit [CharZero k] in
private theorem transportComponent33 (o : Weight.Labels I) (x : (polyOps k o W).Zero n) (b : ℕ) :
    transport k o W n x b = alignIn k I W n b (zero_sub (b:ℤ)).symm (x b) := rfl

omit [CharZero k] in
private theorem selectedRelativeTransportRangeAt33
    (o : Weight.Labels I) (x : (polyOps k o W).Zero n)
    (hx : (actualRelativeSourceWindows33 (k:=k) o W).zeroRange x) (b m : ℕ) :
    (transport k o W n x b).val m∈relativeTensorRange33
      (k:=k) (B:=towerIn k I W (0-(b:ℤ)) m) (U:=↥(piece k n b))
      (relativeSourceWindow33 (k:=k) (I:=I) W ((0-(b:ℤ))+1) m) := by
  rw [transportComponent33 o x b]
  have h : (x b).val m∈relativeTensorRange33
      (k:=k) (B:=towerIn k I W (-(b:ℤ)) m) (U:=↥(piece k n b))
      (relativeSourceWindow33 (k:=k) (I:=I) W (-(b:ℤ)+1) m) := hx b m
  exact alignIn_relativeRange33 b m (zero_sub (b:ℤ)).symm (x b) h

theorem actualSelectedNativeOnFormsRelative33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1<W)
    (x : (polyOps k o W).Zero n)
    (hx : (actualRelativeSourceWindows33 (k:=k) o W).zeroRange x) :
    (actualRelativeTargetWindows33 P .even (W:ℤ)).zeroRange
      (onForms o ((Cubic.selected A o P).flow hw) x) := by
  intro a m
  change (pointGrade ((Cubic.selected A o P).flow hw) (transport k o W n x) a).val m∈
    relativeTensorRange33 (U:=↥(piece k n a)) (relativeTargetWindow33 P .even (W:ℤ) (-(a:ℤ)+1) m)
  exact actualSelectedRelativePointGradeRange33 A o P hw (transport k o W n x) a m
    (fun b=>selectedRelativeTransportRangeAt33 o x hx b m)

def actualSelectedRelativeNativeMCMap33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1<W)
    (hs : Swap ((Cubic.selected A o P).flow hw)) (hc : Core ((Cubic.selected A o P).flow hw) o) :
    Map (actualRelativeSourceWindows33 (k:=k) o W).imageLocus33
      (actualRelativeTargetWindows33 P .even (W:ℤ)).imageLocus33 where
  app n x :=
    ⟨(mcMap o ((Cubic.selected A o P).flow hw) hs hc).app n x.val,
      actualSelectedNativeOnFormsRelative33 A o P hw x.val.val x.property⟩
  natural u x := Subtype.ext ((mcMap o ((Cubic.selected A o P).flow hw) hs hc).natural u x.val)

#print axioms actualSelectedNativeOnFormsRelative33
#print axioms actualSelectedRelativeNativeMCMap33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
