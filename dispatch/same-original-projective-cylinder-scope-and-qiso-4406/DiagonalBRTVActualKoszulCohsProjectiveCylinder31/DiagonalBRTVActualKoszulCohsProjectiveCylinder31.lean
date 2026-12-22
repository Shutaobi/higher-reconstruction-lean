import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictProjectiveCategory31
import HigherReconstruction.DiagonalBRTVActualKoszulCylinderInterpolate31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyQuotient31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldQuasiTotalInverse31

/-! The exact native K cylinder of a termwise projective object is
inside the same strict projective subcategory. It gives actual
homotopy equality already in that localization, not merely in q31. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
open DiagonalTower (Quasi)
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem nativeKoszulProd_projectiveTerms31 {A B : KoszulBounded31 F}
    (hA : NativeBoundedProjective31 A.base) (hB : NativeBoundedProjective31 B.base) :
    NativeBoundedProjective31 (nativeKoszulProd31 A B).base := by
  intro i
  change Module.Projective (P k I) (A.base.cochain.X i × B.base.cochain.X i)
  letI := hA i
  letI := hB i
  infer_instance

def actualKoszulCohsProjectiveCylinder31 (A : actualKoszulFiniteProjectiveObj31 F) :
    actualKoszulFiniteProjectiveObj31 F :=
  ⟨nativeKoszulCyl31 A.val,nativeKoszulProd_projectiveTerms31 A.property
    (foldNativeConeIsProjective31 (𝟙 A.val) A.property A.property)⟩

theorem actualKoszulCohsProjectiveQ_homotopic31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (f g : A ⟶ B) (h : nativeKoszulHomotopyRel31 F f g) :
    (actualKoszulCohsProjectiveQ31 F).map f = (actualKoszulCohsProjectiveQ31 F).map g := by
  obtain ⟨η,hD,hH⟩ := h
  let Q := actualKoszulCohsProjectiveQ31 F
  let Z := actualKoszulCohsProjectiveCylinder31 A
  let i₀ : A ⟶ Z := nativeKoszulCylIn0_31 A.val
  let i₁ : A ⟶ Z := nativeKoszulCylIn1_31 A.val
  let p : Z ⟶ A := nativeKoszulCylProj31 A.val
  let c : Z ⟶ B := nativeKoszulCylInterpolate31 f g η hD hH
  have ep₀ : i₀ ≫ p = 𝟙 A := nativeKoszulCylIn0_proj31 A.val
  have ep₁ : i₁ ≫ p = 𝟙 A := nativeKoszulCylIn1_proj31 A.val
  have ec₀ : i₀ ≫ c = g := nativeKoszulCylInterpolate_in0_31 f g η hD hH
  have ec₁ : i₁ ≫ c = f := nativeKoszulCylInterpolate_in1_31 f g η hD hH
  letI : IsIso (Q.map p) := (actualKoszulCohsProjectiveQuasi31 F).Q_inverts p (nativeKoszulCylProj_quasi31 A.val)
  have hi : Q.map i₀ = Q.map i₁ := by
    apply (cancel_mono (Q.map p)).mp
    rw [← Q.map_comp,← Q.map_comp,ep₀,ep₁]
  have hc := congrArg (fun j => j ≫ Q.map c) hi
  change Q.map i₀ ≫ Q.map c = Q.map i₁ ≫ Q.map c at hc
  rw [← Q.map_comp,← Q.map_comp,ec₀,ec₁] at hc
  exact hc.symm

#print axioms nativeKoszulProd_projectiveTerms31
#print axioms actualKoszulCohsProjectiveCylinder31
#print axioms actualKoszulCohsProjectiveQ_homotopic31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
