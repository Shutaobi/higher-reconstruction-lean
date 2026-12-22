import HigherReconstruction.DiagonalSection31DROriginalFixedStrictMCMaps31
import HigherReconstruction.HRFormsPointZero

/-! The original Hochschild vertex on the fixed and odd sides is the
same Ω₀ point on the installed all-simplex carrier. The common scalar
calculation is over the literal positive quotient tower. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]

private def originalSideUnit31 (P : Palette k I) (j : Side) (W : ℕ)
    (x : Pos P j (W:ℤ) 1) : ((originalHochSideOps31 P j W).D 1).Limit (piece k 0 0) :=
  (originalHochSideTower31 P j W 1).pureSection (fun m => IntervalQuotient.cut P j (W:ℤ) 1 m x)
    (fun _ _ _ => rfl) (unitForm k 0)

private theorem originalSideUnit_scalar31 (P : Palette k I) (j : Side) (W : ℕ)
    (x : Pos P j (W:ℤ) 1) (m : ℕ) :
    TensorProduct.rid k (Trunc P j (W:ℤ) 1 m)
        ((asScalar k).toLinearMap.lTensor (Trunc P j (W:ℤ) 1 m) ((originalSideUnit31 P j W x).val m)) =
      IntervalQuotient.cut P j (W:ℤ) 1 m x := by
  change TensorProduct.rid k (Trunc P j (W:ℤ) 1 m)
    ((asScalar k).toLinearMap.lTensor (Trunc P j (W:ℤ) 1 m)
      (IntervalQuotient.cut P j (W:ℤ) 1 m x ⊗ₜ[k] unitForm k 0)) = _
  rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,LinearEquiv.coe_coe,asScalar_one _ rfl,one_smul]

private theorem originalSidePoint_curvature31 (P : Palette k I) (j : Side) (W : ℕ)
    (x : Pos P j (W:ℤ) 1) :
    let A := originalHochSideOps31 P j W
    A.MC (A.pointEquiv.symm (originalSideUnit31 P j W x)) ↔ MC P j (W:ℤ) x.val := by
  intro A
  let X : A.Zero 0 := A.pointEquiv.symm (originalSideUnit31 P j W x)
  let C : A.One 0 0 := A.horizontal X 0 + (2:k)⁻¹ • A.term X 0 0
  let v (m : ℕ) := IntervalQuotient.cut P j (W:ℤ) 1 m x
  have hd (m : ℕ) : (A.horizontal X 0).val m =
      IntervalQuotient.d P j (W:ℤ) 1 m (v m) ⊗ₜ[k] (1 : Forms k 0) := by
    change (IntervalQuotient.d P j (W:ℤ) 1 m).rTensor (Forms k 0)
      ((piece k 0 0).subtype.lTensor (Trunc P j (W:ℤ) 1 m) (v m ⊗ₜ[k] unitForm k 0)) = _
    rw [LinearMap.lTensor_tmul,LinearMap.rTensor_tmul]
    rfl
  have hb (m : ℕ) : (A.term X 0 0).val m =
      IntervalQuotient.b P j (W:ℤ) 1 1 m (v m) (v m) ⊗ₜ[k] (1 : Forms k 0) := by
    let H : Trunc P j (W:ℤ) 1 m →ₗ[k] Trunc P j (W:ℤ) 1 m →ₗ[k] Trunc P j (W:ℤ) 2 m :=
      A.B 0 0 m
    change HRForms.binary 0 0 0 0 H (v m ⊗ₜ[k] unitForm k 0) (v m ⊗ₜ[k] unitForm k 0) = _
    rw [HRForms.binary_pure]
    have hχ : Weight.χ k (0 : ℤ) = 1 := by simp [Weight.χ]
    have hh : H (v m) (v m) = IntervalQuotient.b P j (W:ℤ) 1 1 m (v m) (v m) := by
      change ((Weight.χ k (0:ℤ) • IntervalQuotient.b P j (W:ℤ) 1 1 m) (v m)) (v m) = _
      simp only [hχ,one_smul]
    change Weight.χ k (0:ℤ) • (H (v m) (v m) ⊗ₜ[k] ((1:Forms k 0) * 1)) = _
    rw [hχ,one_smul,one_mul,hh]
  have read (m : ℕ) : C.val m = IntervalQuotient.curv (v m) ⊗ₜ[k] (1 : Forms k 0) := by
    change (A.horizontal X 0).val m + (2:k)⁻¹ • (A.term X 0 0).val m = _
    rw [hd m,hb m,TensorProduct.smul_tmul',← TensorProduct.add_tmul]
    rfl
  have detect (m : ℕ) (z : Trunc P j (W:ℤ) 2 m) :
      z ⊗ₜ[k] (1 : Forms k 0) = 0 ↔ z = 0 := by
    let V := Trunc P j (W:ℤ) 2 m
    let p : V ⊗[k] Forms k 0 →ₗ[k] V :=
      (TensorProduct.rid k V).toLinearMap.comp ((point k).toLinearEquiv.toLinearMap.lTensor V)
    have hp : p (z ⊗ₜ[k] (1 : Forms k 0)) = z := by
      change TensorProduct.rid k V
        ((point k).toLinearEquiv.toLinearMap.lTensor V (z ⊗ₜ[k] (1 : Forms k 0))) = z
      rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul]
      change point k (1 : Forms k 0) • z = z
      rw [map_one,one_smul]
    constructor
    · intro h
      rw [h,map_zero] at hp
      exact hp.symm
    · rintro rfl
      exact TensorProduct.zero_tmul _ _
  change A.MC X ↔ MC P j (W:ℤ) x.val
  rw [A.point_iff X, IntervalQuotient.vertex_iff x]
  change C = 0 ↔ ∀ m, IntervalQuotient.curv (v m) = 0
  constructor
  · intro h m
    have e := congrArg (fun z : A.One 0 0 => z.val m) h
    change C.val m = 0 at e
    rw [read m] at e
    exact (detect m _).mp e
  · intro h
    apply Subtype.ext
    funext m
    change C.val m = 0
    rw [read m]
    exact (detect m _).mpr (h m)

private def originalSidePointCarrier31 (P : Palette k I) (j : Side) (W : ℕ) :
    Pos P j (W:ℤ) 1 ≃ (originalHochSideOps31 P j W).Zero 0 :=
  ((DR.Hochschild.chart P j (W:ℤ)).trans
    ((originalHochSideTower31 P j W 1).changeEquiv (asScalar k)).symm).trans
      (originalHochSideOps31 P j W).pointEquiv.symm

private theorem originalSidePointCarrier_apply31 (P : Palette k I) (j : Side) (W : ℕ)
    (x : Pos P j (W:ℤ) 1) :
    originalSidePointCarrier31 P j W x =
      (originalHochSideOps31 P j W).pointEquiv.symm (originalSideUnit31 P j W x) := by
  let E : ((originalHochSideOps31 P j W).D 1).Limit (piece k 0 0) ≃
      DR.Hochschild.axis P j (W:ℤ) :=
    (originalHochSideTower31 P j W 1).changeEquiv (asScalar k)
  have e : E.symm (DR.Hochschild.chart P j (W:ℤ) x) = originalSideUnit31 P j W x := by
    apply E.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    funext m
    apply (TensorProduct.rid k (Trunc P j (W:ℤ) 1 m)).injective
    exact (DR.Hochschild.chart_at x m).trans (originalSideUnit_scalar31 P j W x m).symm
  exact congrArg (originalHochSideOps31 P j W).pointEquiv.symm e

def originalHochSidePointEquiv31 (P : Palette k I) (j : Side) (W : ℕ) :
    DR.Vert P j (W:ℤ) ≃ (originalHochSideMC31 P j W).obj 0 := by
  let U : DR.Vert P j (W:ℤ) ≃ {x : Pos P j (W:ℤ) 1 // MC P j (W:ℤ) x.val} :=
    ⟨fun x => ⟨DR.Hochschild.initial x,x.property⟩, fun x => ⟨x.val.val,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  change DR.Vert P j (W:ℤ) ≃
    {x : (originalHochSideOps31 P j W).Zero 0 // (originalHochSideOps31 P j W).MC x}
  refine U.trans ((originalSidePointCarrier31 P j W).subtypeEquiv ?_)
  intro x
  rw [originalSidePointCarrier_apply31]
  exact (originalSidePoint_curvature31 P j W x).symm

theorem originalHochSidePoint_at31 (P : Palette k I) (j : Side) (W : ℕ)
    (u : DR.Vert P j (W:ℤ)) (m : ℕ) :
    (((originalHochSidePointEquiv31 P j W u).val 0).val m) =
      IntervalQuotient.cut P j (W:ℤ) 1 m (DR.Hochschild.initial u) ⊗ₜ[k] unitForm k 0 := by
  have e : (originalHochSidePointEquiv31 P j W u).val =
      (originalHochSideOps31 P j W).pointEquiv.symm
        (originalSideUnit31 P j W (DR.Hochschild.initial u)) :=
    originalSidePointCarrier_apply31 P j W (DR.Hochschild.initial u)
  exact congrArg (fun z : (originalHochSideOps31 P j W).Zero 0 => (z 0).val m) e

theorem originalHochSidePoint_scalar31 (P : Palette k I) (j : Side) (W : ℕ)
    (u : DR.Vert P j (W:ℤ)) (m : ℕ) :
    TensorProduct.rid k (Trunc P j (W:ℤ) 1 m)
      ((asScalar k).toLinearMap.lTensor (Trunc P j (W:ℤ) 1 m)
        (((originalHochSidePointEquiv31 P j W u).val 0).val m)) =
      IntervalQuotient.cut P j (W:ℤ) 1 m (DR.Hochschild.initial u) := by
  rw [originalHochSidePoint_at31,LinearMap.lTensor_tmul,TensorProduct.rid_tmul,
    LinearEquiv.coe_coe,asScalar_one _ rfl,one_smul]

#print axioms originalHochSidePointEquiv31
#print axioms originalHochSidePoint_at31
#print axioms originalHochSidePoint_scalar31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
