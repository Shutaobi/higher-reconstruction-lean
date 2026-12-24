import HigherReconstruction.PaperJoins.Sec033ActualRelativeZeroOneRangeNativeScalarPolynomialIff
import HigherReconstruction.PaperJoins.Sec033ActualRelativeWindowMembershipFullCoefficientIff
import HigherReconstruction.PaperJoins.Sec031ActualNativeSourceAndEvenDRLines
import HigherReconstruction.PaperJoins.Sec033ActualRelativeScalarIntervalGivesFormalRightEquivalence

/-! Actual source points and reflection of actual relative polynomial
arcs to the old Step with both complete coefficient families eta-free.
The very same coefficients are reconstructed and used in Step.master
and Step.gauge; a merely absolute existence of a Step would not suffice. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval
open DR.Simplicial
open scoped TensorProduct Classical
open Finset
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {W : ℕ} (o : Weight.Labels I)
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

abbrev RelativeSourceVert33 := {u : Left o W k // Weight.EtaFree33 u.val}

def relativeSourcePoints33 :
    RelativeSourceVert33 (k:=k) (W:=W) o ≃ (actualRelativeSourceWindows33 (k:=k) o W).imageLocus33.obj 0 :=
  (nativeSourcePoints31 (k:=k) (W:=W) o).subtypeEquiv (fun u=>by
    rw [RelativeWindowOps33.zeroRange_nativePoint_iff33]
    simp only [nativeSourcePointWindowExact31]
    exact (relativeSourceWindow_all_iff33 (DR.Vectors.initial u)).symm)

theorem relativeNativeSourceArcStep33
    (u v : RelativeSourceVert33 (W:=W) (k:=k) o)
    (edge : (actualRelativeSourceWindows33 (k:=k) o W).imageLocus33.Arc
      (relativeSourcePoints33 o u) (relativeSourcePoints33 o v)) :
    ∃ r : Weight.Step o W u.val.val v.val.val,
      (∀ t,Weight.EtaFree33 (r.p t)) ∧ (∀ t,Weight.EtaFree33 (r.q t)) := by
  let A := polyOps k o W
  let z : A.Zero 1 := edge.val.val.val
  have hstart : A.restrict (fun _ : Fin 1 => (1:Fin 2)) z =
      (nativeSourcePoints31 o u.val).val :=
    congrArg (fun x : (actualRelativeSourceWindows33 (k:=k) o W).imageLocus33.obj 0=>x.val.val) edge.property.1
  have hfinish : A.restrict (fun _ : Fin 1 => (0:Fin 2)) z =
      (nativeSourcePoints31 o v.val).val :=
    congrArg (fun x : (actualRelativeSourceWindows33 (k:=k) o W).imageLocus33.obj 0=>x.val.val) edge.property.2
  have hL := (nativeActualLineLaws31 A (nativeSourceIntervalMixedFlip31 (W:=W) o)
    (nativeSourcePoints31 o u.val).val (nativeSourcePoints31 o v.val).val z).mp
      ⟨edge.val.val.property,hstart,hfinish⟩
  have hR := ((actualRelativeSourceWindows33 (k:=k) o W).zeroRange_nativeInterval_iff33 z).mp edge.val.property
  let q := intervalPairRead31 A z
  let X := DR.Vectors.coefficients k I W 1 q.1
  let Y := DR.Vectors.coefficients k I W 0 q.2
  have laws (m : ℕ) : Weight.Shell.At o (DR.Vectors.initial u.val) (DR.Vectors.initial v.val) m
      (X.val m) (Y.val m) := by
    apply (DR.Vectors.level_iff u.val v.val m _ _).mp
    change DR.Vectors.level u.val v.val m (q.1.val m) (q.2.val m)
    rw [DR.Vectors.level,←nativeSourcePointWindowExact31,←nativeSourcePointWindowExact31]
    have h10 : A.B 0 (-1) m = DR.Vectors.op o k W 1 0 m := by
      change Weight.χ k 0 • DR.Vectors.op o k W 1 0 m=_
      norm_num [Weight.χ]
    have h11 : A.B 0 0 m = DR.Vectors.op o k W 1 1 m := by
      change Weight.χ k 0 • DR.Vectors.op o k W 1 1 m=_
      norm_num [Weight.χ]
    have H := hL m
    rw [h10,h11] at H
    exact H
  obtain ⟨a,ha⟩ := Weight.poly_surjective X
  obtain ⟨b,hb⟩ := Weight.poly_surjective Y
  have e (m : ℕ) : Weight.Shell.At o (DR.Vectors.initial u.val) (DR.Vectors.initial v.val) m
      (Weight.polyAt a m) (Weight.polyAt b m) := by
    change Weight.Shell.At o (DR.Vectors.initial u.val) (DR.Vectors.initial v.val) m
      ((Weight.toPolys k I W 1 a).val m) ((Weight.toPolys k I W 0 b).val m)
    rw [ha,hb]
    exact laws m
  have init := (Weight.Shell.initial a (DR.Vectors.initial u.val)).mpr (fun m=>(e m).zero)
  have final := (Weight.endpoint_quotients a (DR.Vectors.initial v.val)).mpr (fun m=>(e m).one)
  have hc (t : ℕ) := (Weight.Shell.curvature_iff o a t).mpr (fun m=>(e m).curvature t)
  have he (t : ℕ) := (Weight.Shell.evolution_iff o a b t).mpr (fun m=>(e m).evolution t)
  let R : Weight.Step o W u.val.val v.val.val :=
    ⟨a.val,b.val,Weight.stream_iff.mp a.property,Weight.stream_iff.mp b.property,
      (fun t s=>by
        have H := hc t
        rw [Weight.normalize_sum] at H
        have eq := congrFun H s
        rw [Finset.sum_apply] at eq
        exact eq),
      (fun t s=>by
        have E := congrFun (he t) s
        simp only [Weight.mixed,Pi.smul_apply,Finset.sum_apply] at E
        exact E),
      init,final⟩
  refine ⟨R,?_,?_⟩
  · intro t
    change Weight.EtaFree33 (a.val t)
    apply (relativeSourceWindow_all_iff33 (Weight.Shell.coeff a t)).mp
    intro m
    change (Weight.toPolys k I W 1 a).val m t ∈ relativeSourceWindow33 W 1 m
    rw [ha]
    exact (hR m t).1
  · intro t
    change Weight.EtaFree33 (b.val t)
    apply (relativeSourceWindow_all_iff33 (Weight.Shell.coeff b t)).mp
    intro m
    change (Weight.toPolys k I W 0 b).val m t ∈ relativeSourceWindow33 W 0 m
    rw [hb]
    exact (hR m t).2

#print axioms relativeSourcePoints33
#print axioms relativeNativeSourceArcStep33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
