import HigherReconstruction.DiagonalSection31DROriginalHochEvenPointCurvature31
import HigherReconstruction.HRFormsMCModel

/-! Exact identification of the original even Hochschild MC vertices
with Ω₀ of the already installed simplicial object, through the same
scalar units appearing in the original endpoint formulas. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

def nativeHochEvenPointCarrier31 (P : Palette k I) (W : ℕ) :
    Pos P .even (W:ℤ) 1 ≃ (hochOps P W).Zero 0 :=
  ((DR.Hochschild.chart P .even (W:ℤ)).trans (tgtAxis P W).symm).trans
    (hochOps P W).pointEquiv.symm

theorem nativeHochEvenPointCarrier_apply31 (P : Palette k I) (W : ℕ)
    (x : Pos P .even (W:ℤ) 1) :
    nativeHochEvenPointCarrier31 P W x = (hochOps P W).pointEquiv.symm (tgtUnit x) := by
  have e : (tgtAxis P W).symm (DR.Hochschild.chart P .even (W:ℤ) x) = tgtUnit x := by
    apply (tgtAxis P W).injective
    rw [Equiv.apply_symm_apply]
    exact (tgtUnit_chart x).symm
  exact congrArg (hochOps P W).pointEquiv.symm e

def nativeHochEvenPointEquiv31 (P : Palette k I) (W : ℕ) :
    DR.Vert P .even (W:ℤ) ≃ (hochMC P W).obj 0 := by
  let U : DR.Vert P .even (W:ℤ) ≃ {x : Pos P .even (W:ℤ) 1 // MC P .even (W:ℤ) x.val} :=
    ⟨fun x => ⟨DR.Hochschild.initial x, x.property⟩, fun x => ⟨x.val.val, x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  change DR.Vert P .even (W:ℤ) ≃ {x : (hochOps P W).Zero 0 // (hochOps P W).MC x}
  refine U.trans ((nativeHochEvenPointCarrier31 P W).subtypeEquiv ?_)
  intro x
  rw [nativeHochEvenPointCarrier_apply31]
  exact (nativeHochEvenPoint_curvature_iff31 P W x).symm

theorem nativeHochEvenPointEquiv_val31 (P : Palette k I) (W : ℕ) (u : DR.Vert P .even (W:ℤ)) :
    (show {x : (hochOps P W).Zero 0 // (hochOps P W).MC x}
      from nativeHochEvenPointEquiv31 P W u).val =
      (hochOps P W).pointEquiv.symm (tgtUnit (DR.Hochschild.initial u)) := by
  change nativeHochEvenPointCarrier31 P W (DR.Hochschild.initial u) = _
  exact nativeHochEvenPointCarrier_apply31 P W (DR.Hochschild.initial u)

#print axioms nativeHochEvenPointCarrier_apply31
#print axioms nativeHochEvenPointEquiv_val31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
