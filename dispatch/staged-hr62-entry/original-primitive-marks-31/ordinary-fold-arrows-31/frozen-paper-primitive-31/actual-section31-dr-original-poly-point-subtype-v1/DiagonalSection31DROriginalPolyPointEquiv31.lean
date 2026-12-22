import HigherReconstruction.DiagonalSection31DROriginalPolyPointCurvature31
import HigherReconstruction.HRFormsMCModel

/-! The original source vertices are the actual 0-simplices of the
installed all-simplex MC object; the exact underlying point is the
one already used by the two Ω₁ endpoint reads. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart

section
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]

def nativePolyPointCarrier31 (o : Weight.Labels I) (W : ℕ) :
    Weight.Pos k I W 1 ≃ (polyOps k o W).Zero 0 :=
  ((DR.Vectors.chart k I W).trans (srcAxis k I W).symm).trans
    (polyOps k o W).pointEquiv.symm

theorem nativePolyPointCarrier_apply31 (o : Weight.Labels I) (W : ℕ)
    (x : Weight.Pos k I W 1) :
    nativePolyPointCarrier31 o W x = (polyOps k o W).pointEquiv.symm (srcUnit x) := by
  have h : (srcAxis k I W).symm (DR.Vectors.chart k I W x) = srcUnit x := by
    apply (srcAxis k I W).injective
    rw [Equiv.apply_symm_apply]
    exact (srcUnit_chart x).symm
  exact congrArg (polyOps k o W).pointEquiv.symm h
end

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

def nativePolyPointEquiv31 (o : Weight.Labels I) (W : ℕ) :
    Left o W k ≃ (polyMC k o W).obj 0 := by
  let U : Left o W k ≃ {x : Weight.Pos k I W 1 // Weight.Point o W x.val} :=
    ⟨fun x => ⟨DR.Vectors.initial x, x.property⟩, fun x => ⟨x.val.val, x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  change Left o W k ≃ {x : (polyOps k o W).Zero 0 // (polyOps k o W).MC x}
  refine U.trans ((nativePolyPointCarrier31 o W).subtypeEquiv ?_)
  intro x
  rw [nativePolyPointCarrier_apply31]
  exact (nativePolyPoint_curvature_iff31 o W x).symm

theorem nativePolyPointEquiv_val31 (o : Weight.Labels I) (W : ℕ) (u : Left o W k) :
    (show {x : (polyOps k o W).Zero 0 // (polyOps k o W).MC x}
      from nativePolyPointEquiv31 o W u).val =
      (polyOps k o W).pointEquiv.symm (srcUnit (DR.Vectors.initial u)) := by
  change nativePolyPointCarrier31 o W (DR.Vectors.initial u) = _
  exact nativePolyPointCarrier_apply31 o W (DR.Vectors.initial u)

#print axioms nativePolyPointCarrier_apply31
#print axioms nativePolyPointEquiv_val31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
