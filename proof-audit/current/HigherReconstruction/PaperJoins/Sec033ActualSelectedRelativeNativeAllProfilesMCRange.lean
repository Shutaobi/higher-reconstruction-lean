import HigherReconstruction.PaperJoins.Sec033ActualSelectedRelativeNativeFiniteTaylorRows
import HigherReconstruction.HRFormsCarrier
import HigherReconstruction.HRFormsShared

/-! Every total exterior profile, and every finite arity cut of the actual
selected Taylor series, belongs to the tensor image of the relative
Hochschild window. Thus the original all-dimensional mcMap preserves
the relative carrier, with no change to the signs or finite cutoff. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed LinearRoof
open NativeOddPhysicalRows31
open scoped TensorProduct Classical
variable {k I K : Type} [Field K] [LinearOrder K] [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {W r n : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

omit [CharZero k] in
private theorem alignOut_relativeRange33 (P : Palette k I) {p q : ℤ}
    (e : p=q) (x : OutDegree P W p n) (m : ℕ)
    (hx : x.val m∈relativeTensorRange33 (U:=Forms k n) (relativeTargetWindow33 P .even (W:ℤ) (p+1) m)) :
    (alignOut P W n e x).val m∈relativeTensorRange33 (U:=Forms k n)
      (relativeTargetWindow33 P .even (W:ℤ) (q+1) m) := by
  subst q
  exact hx

/-- All (including mixed nonzero form-degree) input profiles. -/
theorem actualSelectedRelativeProfileRange33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1<W)
    (t : Fin r→ℤ) (h : 0<r) (f : ℕ) (u : Profiles r f)
    (x : ∀ i,TotalInputs k I W t n i) (m : ℕ)
    (hx : ∀ i (a : ℕ),(x i a).val m∈relativeTensorRange33 (k:=k) (B:=towerIn k I W (t i-(a:ℤ)) m) (U:=↥(piece k n a))
      (relativeSourceWindow33 (k:=k) (I:=I) W ((t i-(a:ℤ))+1) m)) :
    (profileRow ((Cubic.selected A o P).flow hw) t h n u x).val m∈
      relativeTensorRange33 (U:=Forms k n) (relativeTargetWindow33 P .even (W:ℤ) (((∑ i,t i)-f)+1) m) := by
  rw [profile_at]
  apply alignOut_relativeRange33
  exact actualSelectedRelativeTensorTaylorRow33 A o P hw (t-extDegrees u) (extDegrees u) h
    (fun i=>x i (u.val i).val) m (fun i=>hx i (u.val i).val)

theorem actualSelectedRelativeTotalRange33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1<W)
    (t : Fin r→ℤ) (h : 0<r) (f : ℕ) (x : ∀ i,TotalInputs k I W t n i) (m : ℕ)
    (hx : ∀ i (a : ℕ),(x i a).val m∈relativeTensorRange33 (k:=k) (B:=towerIn k I W (t i-(a:ℤ)) m) (U:=↥(piece k n a))
      (relativeSourceWindow33 (k:=k) (I:=I) W ((t i-(a:ℤ))+1) m)) :
    (totalRow ((Cubic.selected A o P).flow hw) t h n f x).val m∈
      relativeTensorRange33 (U:=Forms k n) (relativeTargetWindow33 P .even (W:ℤ) (((∑ i,t i)-f)+1) m) := by
  change HRForms.project (U:=Forms k n) (towerOut P W ((∑ i,t i)-f))
    (downOut P W ((∑ i,t i)-f)) m (totalRow ((Cubic.selected A o P).flow hw) t h n f x)∈_
  rw [totalRow,MultilinearMap.sum_apply,map_sum]
  exact Submodule.sum_mem _ (fun u _=>actualSelectedRelativeProfileRange33 A o P hw t h f u x m hx)

theorem actualSelectedRelativePointTermRange33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1<W)
    (f : ℕ) (x : TotalZero k I W n) (m j : ℕ)
    (hx : ∀ a : ℕ,(x a).val m∈relativeTensorRange33 (k:=k) (B:=towerIn k I W (0-(a:ℤ)) m) (U:=↥(piece k n a))
      (relativeSourceWindow33 (k:=k) (I:=I) W ((0-(a:ℤ))+1) m)) :
    (pointTerm ((Cubic.selected A o P).flow hw) f x j).val m∈
      relativeTensorRange33 (U:=Forms k n) (relativeTargetWindow33 P .even (W:ℤ) (-(f:ℤ)+1) m) := by
  change HRForms.project (U:=Forms k n) (towerOut P W (-(f:ℤ)))
    (downOut P W (-(f:ℤ))) m (pointTerm ((Cubic.selected A o P).flow hw) f x j)∈_
  rw [pointTerm,map_smul]
  apply Submodule.smul_mem
  apply alignOut_relativeRange33
  exact actualSelectedRelativeTotalRange33 A o P hw (fun _ : Fin (j+1)=>0) (Nat.succ_pos j)
    f (fun _=>x) m (fun _ a=>hx a)

theorem actualSelectedRelativePointGradeRange33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1<W)
    (x : TotalZero k I W n) (f m : ℕ)
    (hx : ∀ a : ℕ,(x a).val m∈relativeTensorRange33 (k:=k) (B:=towerIn k I W (0-(a:ℤ)) m) (U:=↥(piece k n a))
      (relativeSourceWindow33 (k:=k) (I:=I) W ((0-(a:ℤ))+1) m)) :
    (pointGrade ((Cubic.selected A o P).flow hw) x f).val m∈
      relativeTensorRange33 (U:=↥(piece k n f)) (relativeTargetWindow33 P .even (W:ℤ) (-(f:ℤ)+1) m) := by
  apply relativeTensorRange_of_formSubtype33
  have e := congrArg (fun z : OutDegree P W (-(f:ℤ)) n=>z.val m)
    (pointGrade_read ((Cubic.selected A o P).flow hw) x f)
  change (piece k n f).subtype.lTensor (towerOut P W (-(f:ℤ)) m) _ = _ at e
  rw [e,pointForm]
  dsimp only
  rw [Tower.sumCuts_at]
  exact Submodule.sum_mem _ (fun j _=>actualSelectedRelativePointTermRange33 A o P hw f x m j hx)

#print axioms actualSelectedRelativeProfileRange33
#print axioms actualSelectedRelativeTotalRange33
#print axioms actualSelectedRelativePointTermRange33
#print axioms actualSelectedRelativePointGradeRange33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
