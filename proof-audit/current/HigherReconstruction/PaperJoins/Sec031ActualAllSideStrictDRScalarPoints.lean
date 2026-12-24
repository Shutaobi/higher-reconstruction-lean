import HigherReconstruction.PaperJoins.Sec031ActualAllSideFullStrictDRMCMap
import HigherReconstruction.PaperJoins.Sec031ActualStrictNativeOmegaEdgesAndDegeneracy
import HigherReconstruction.HRFormsPointZero

/-! Recognize the genuine Ω₀ vertices of every original odd/fixed/even
side, and identify the actual all-simplex strict map's action with the
original straight R. No inverse or new point is supplied by a caller. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {j l : Side} {M : ℤ} {R : Module.End k (Arrays P)}

def actualSideAxis31 (P : Palette k I) (j : Side) (M : ℤ) :
    (actualSideTower31 P j M 1).Limit (piece k 0 0) ≃ DR.Hochschild.axis P j M :=
  (actualSideTower31 P j M 1).changeEquiv (asScalar k)

def actualSideUnit31 (x : Pos P j M 1) : (actualSideTower31 P j M 1).Limit (piece k 0 0) :=
  (actualSideTower31 P j M 1).pureSection (fun m => cut P j M 1 m x)
    (fun _ _ _ => rfl) (unitForm k 0)

theorem actualSideUnit_chart31 (x : Pos P j M 1) :
    actualSideAxis31 P j M (actualSideUnit31 x) = DR.Hochschild.chart P j M x := by
  apply Subtype.ext
  funext m
  apply (TensorProduct.rid k (Trunc P j M 1 m)).injective
  rw [DR.Hochschild.chart_at]
  change TensorProduct.rid k (Trunc P j M 1 m)
    ((asScalar k).toLinearMap.lTensor _ (cut P j M 1 m x ⊗ₜ[k] unitForm k 0)) = _
  rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,LinearEquiv.coe_coe,asScalar_one _ rfl,one_smul]

def actualSideScalarZero31 (x : Pos P j M 1) : (actualSideOps31 P j M).Zero 0 :=
  (actualSideOps31 P j M).pointEquiv.symm (actualSideUnit31 x)

private theorem actualSideScalarHor31 (x : Pos P j M 1) (m : ℕ) :
    ((actualSideOps31 P j M).horizontal (actualSideScalarZero31 x) 0).val m =
      IntervalQuotient.d P j M 1 m (cut P j M 1 m x) ⊗ₜ[k] (1 : Forms k 0) := by
  rw [Ops.horizontal,Chain.horizontal_at,Ops.read,changeForm_at]
  change (IntervalQuotient.d P j M 1 m).rTensor (Forms k 0)
    ((piece k 0 0).subtype.lTensor (Trunc P j M 1 m)
      (cut P j M 1 m x ⊗ₜ[k] unitForm k 0)) = _
  rw [LinearMap.lTensor_tmul,LinearMap.rTensor_tmul]; rfl

private theorem actualSideScalarTerm31 (x : Pos P j M 1) (m : ℕ) :
    ((actualSideOps31 P j M).term (actualSideScalarZero31 x) 0 0).val m =
      IntervalQuotient.b P j M 1 1 m (cut P j M 1 m x) (cut P j M 1 m x) ⊗ₜ[k] (1 : Forms k 0) := by
  change HRForms.binary 0 0 0 0 (Weight.χ k 0 • IntervalQuotient.b P j M 1 1 m)
    (cut P j M 1 m x ⊗ₜ[k] unitForm k 0) (cut P j M 1 m x ⊗ₜ[k] unitForm k 0) = _
  rw [HRForms.binary_pure]
  simp [Weight.χ,unitForm]

set_option maxHeartbeats 1200000 in
theorem actualSideScalarMC31 (x : Pos P j M 1) :
    MC P j M x.val ↔ (actualSideOps31 P j M).MC (actualSideScalarZero31 x) := by
  rw [IntervalQuotient.vertex_iff,Ops.point_iff]
  let A := actualSideOps31 P j M
  let z := actualSideScalarZero31 x
  have e (m : ℕ) : (A.horizontal z 0 + (2:k)⁻¹ • A.term z 0 0).val m =
      IntervalQuotient.curv (cut P j M 1 m x) ⊗ₜ[k] (1 : Forms k 0) := by
    change (A.horizontal z 0).val m + (2:k)⁻¹ • (A.term z 0 0).val m = _
    rw [actualSideScalarHor31,actualSideScalarTerm31,IntervalQuotient.curv,
      TensorProduct.add_tmul,TensorProduct.smul_tmul']
  constructor
  · intro h
    apply Subtype.ext
    funext m
    rw [e,h m,TensorProduct.zero_tmul]; rfl
  · intro h m
    have ht : IntervalQuotient.curv (cut P j M 1 m x) ⊗ₜ[k] (1 : Forms k 0) = 0 := by
      rw [← e m,h]
      rfl
    have hh := congrArg ((HRForms.point k).toLinearEquiv.toLinearMap.lTensor (Trunc P j M 2 m)) ht
    simp only [LinearMap.lTensor_tmul,LinearEquiv.coe_coe,map_zero] at hh
    have he := congrArg (TensorProduct.rid k (Trunc P j M 2 m)) hh
    simp only [TensorProduct.rid_tmul,map_zero] at he
    change (HRForms.point k (1 : Forms k 0)) • IntervalQuotient.curv (cut P j M 1 m x) = 0 at he
    simpa only [map_one,one_smul] using he

def actualSideScalarEquiv31 (P : Palette k I) (j : Side) (M : ℤ) :
    Pos P j M 1 ≃ (actualSideOps31 P j M).Zero 0 :=
  ((DR.Hochschild.chart P j M).trans (actualSideAxis31 P j M).symm).trans
    (actualSideOps31 P j M).pointEquiv.symm

theorem actualSideScalarEquiv_at31 (x : Pos P j M 1) :
    actualSideScalarEquiv31 P j M x = actualSideScalarZero31 x := by
  change (actualSideOps31 P j M).pointEquiv.symm ((actualSideAxis31 P j M).symm
    (DR.Hochschild.chart P j M x)) = _
  rw [← actualSideUnit_chart31 x,Equiv.symm_apply_apply]; rfl

def actualSidePoints31 (P : Palette k I) (j : Side) (M : ℤ) :
    DR.Vert P j M ≃ (actualSideMC31 P j M).obj 0 :=
  let e : DR.Vert P j M ≃ {x : Pos P j M 1 // MC P j M x.val} :=
    ⟨fun x => ⟨DR.Hochschild.initial x,x.property⟩,fun x => ⟨x.val.val,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  e.trans ((actualSideScalarEquiv31 P j M).subtypeEquiv (fun x => by
    rw [actualSideScalarEquiv_at31]; exact actualSideScalarMC31 x))

theorem actualSideStrictVertex31 (D₀ : DRData P j l M R) (u : DR.Vert P j M) :
    (actualSidePoints31 P l M) (DR.straight D₀ u) =
      (actualSideStrictMCMap31 D₀).app 0 ((actualSidePoints31 P j M) u) := by
  apply Subtype.ext
  change actualSideScalarEquiv31 P l M (DR.Hochschild.initial (DR.straight D₀ u)) =
    actualSideZeroArrow31 D₀ (actualSideScalarEquiv31 P j M (DR.Hochschild.initial u))
  rw [actualSideScalarEquiv_at31,actualSideScalarEquiv_at31]
  apply (actualSideOps31 P l M).pointEquiv.injective
  change actualSideUnit31 (DR.Hochschild.initial (DR.straight D₀ u)) =
      actualSideFormMap31 D₀ 1 (piece k 0 0) (actualSideUnit31 (DR.Hochschild.initial u))
  apply Subtype.ext
  funext m
  rw [actualSideFormMap_at31]
  change cut P l M 1 m (DR.Hochschild.initial (DR.straight D₀ u)) ⊗ₜ[k] unitForm k 0 =
      (strictNativeTrunc31 D₀ 1 m).rTensor (piece k 0 0)
        (cut P j M 1 m (DR.Hochschild.initial u) ⊗ₜ[k] unitForm k 0)
  rw [LinearMap.rTensor_tmul,strictNative_cut31,strictNative_initial31]

#print axioms actualSideScalarMC31
#print axioms actualSidePoints31
#print axioms actualSideStrictVertex31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
