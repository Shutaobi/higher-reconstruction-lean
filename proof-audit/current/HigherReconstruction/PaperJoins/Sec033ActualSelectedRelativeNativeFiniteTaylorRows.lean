import HigherReconstruction.PaperJoins.Sec033ActualNativeRelativeSourceTargetWindows
import HigherReconstruction.PaperJoins.Sec033ActualRelativeTensorSignedRange
import HigherReconstruction.PaperJoins.Sec033ActualSelectedCompleteEtaFreeEvenOddTaylorBalancing
import HigherReconstruction.HRFormsCompleted

/-! Each genuine selected finite Taylor row maps the exact relative
window images into the relative output image. The proof uses the
already established all-arity completed eta-free Taylor identity,
evaluated on arbitrary relative representatives, not a representative
chosen by the old unrestricted section. -/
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
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

theorem actualSelectedRelativeFiniteTaylorRow33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1<W)
    (p : Fin r→ℤ) (h : 0<r) (m : ℕ) (x : ∀ i, Slots k I W p m i)
    (hx : ∀ i,x i∈relativeSourceWindow33 W (p i+1) m) :
    win ((Cubic.selected A o P).flow hw) p h m x ∈
      relativeTargetWindow33 P .even (W:ℤ) ((∑ i,p i)+1) m := by
  let T := (Cubic.selected A o P).flow hw
  have hh (i : Fin r) := Submodule.mem_map.mp (hx i)
  choose u hu he using hh
  have e : x = fun i=>Weight.window k I W (p i+1) m (u i) := (funext he).symm
  rw [e,win_at]
  refine Submodule.mem_map.mpr ⟨positive T p h u,?_,rfl⟩
  change PeriodBalanced33 1 (positive T p h u).val
  rw [positive_eval,eval,List.map_ofFn]
  exact originalSelectedCompleteEtaFreeEvenBalanced33 A o P hw (fun i=>p i+1)
    (fun i=>(u i).val) (fun i=>(u i).property) hu

omit [CharZero k] in
private theorem completedRow_relative33
    (Q : HRForms.Row k r) (p e : Fin r→ℤ) (m n : ℕ)
    (S : ∀ i,Submodule k ((Q.source i).G m)) (H : Submodule k (Q.target.G m))
    (hQ : ∀ v, (∀ i,v i∈S i) → Q.raw m v∈H)
    (x : ∀ i,Q.Inputs e n i)
    (hx : ∀ i,(x i).val m∈relativeTensorRange33 (U:=↥(piece k n (e i))) (S i)) :
    (Q.complete p e n x).val m∈relativeTensorRange33 (U:=Forms k n) H := by
  rw [Row.complete_at]
  exact signed_relativeRange33 p e (Q.raw m) S H hQ (fun i=>(x i).val m) hx

theorem actualSelectedRelativeTensorTaylorRow33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (hw : 1<W)
    (p e : Fin r→ℤ) (h : 0<r)
    (x : ∀ i,(coded ((Cubic.selected A o P).flow hw) p h).Inputs e n i) (m : ℕ)
    (hx : ∀ i, (x i).val m∈
      relativeTensorRange33 (U:=↥(piece k n (e i))) (relativeSourceWindow33 W (p i+1) m)) :
    ((coded ((Cubic.selected A o P).flow hw) p h).complete p e n x).val m ∈
      relativeTensorRange33 (U:=Forms k n) (relativeTargetWindow33 P .even (W:ℤ) ((∑ i,p i)+1) m) := by
  let T := (Cubic.selected A o P).flow hw
  let Q : HRForms.Row k r := coded T p h
  let S (i : Fin r) : Submodule k ((Q.source i).G m) := relativeSourceWindow33 W (p i+1) m
  let H : Submodule k (Q.target.G m) := relativeTargetWindow33 P .even (W:ℤ) ((∑ i,p i)+1) m
  have hQ : ∀ v, (∀ i,v i∈S i) → Q.raw m v∈H :=
    actualSelectedRelativeFiniteTaylorRow33 A o P hw p h m
  exact completedRow_relative33 Q p e m n S H hQ x hx

#print axioms actualSelectedRelativeFiniteTaylorRow33
#print axioms actualSelectedRelativeTensorTaylorRow33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
