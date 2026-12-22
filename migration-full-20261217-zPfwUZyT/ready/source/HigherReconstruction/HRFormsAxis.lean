import HigherReconstruction.HRFormsVertex
import HigherReconstruction.HRFormsDiagonal
import HigherReconstruction.OddRoofDRRecognition

/-! Identification of the literal degree-zero Ω₀ factors with the
very same scalar towers used in the D–R vertex calculation. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
variable {k : Type} [Field k] {U V : Type} [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
set_option maxHeartbeats 700000

def asScalar (k : Type) [Field k] : piece k 0 0 ≃ₗ[k] k :=
  LinearEquiv.ofBijective
    ((point k).toLinearEquiv.toLinearMap.comp (piece k 0 0).subtype) (by
      constructor
      · exact (point k).injective.comp Subtype.val_injective
      · intro c
        exact ⟨⟨algebraMap k _ c, Hom.scalar c⟩, (point k).commutes c⟩)

theorem asScalar_one (v : piece k 0 0) (h : v.val=1) : asScalar k v = 1 := by
  change point k v.val = 1
  rw [h,map_one]

def Tower.changeEquiv (G : Tower k) (e : U ≃ₗ[k] V) : G.Limit U ≃ G.Limit V where
  toFun := changeForm G.G G.down e.toLinearMap
  invFun := changeForm G.G G.down e.symm.toLinearMap
  left_inv x := by
    have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext (fun v => e.symm_apply_apply v)
    rw [changeForm_comp,h,changeForm_id]
  right_inv x := by
    have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext (fun v => e.apply_symm_apply v)
    rw [changeForm_comp,h,changeForm_id]

theorem Tower.zeroOther (G : Tower k) (e : ℤ) (he : e ≠ 0) (v : G.Limit (piece k 0 e)) :
    v = 0 := by
  apply Subtype.ext
  funext m
  change v.val m = 0
  generalize v.val m = y
  induction y with
  | zero => rfl
  | add _ _ h₁ h₂ => rw [h₁,h₂,zero_add]
  | tmul a b =>
    have hb : b = 0 := by
      apply Subtype.ext
      change b.val = 0
      apply (point k).injective
      rw [map_zero]
      exact Hom.vertex b.property he 0
    rw [hb,TensorProduct.tmul_zero]

#print axioms asScalar_one
#print axioms Tower.changeEquiv
#print axioms Tower.zeroOther
end HigherReconstruction.HRForms

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 900000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {W : ℕ} {P : Palette k I}

def srcAxis (k I : Type) [Field k] [DecidableEq I] (W : ℕ) :
    (vectors k I W 0).Limit (piece k 0 0) ≃ DR.Vectors.axis k I W :=
  (vectors k I W 0).changeEquiv (asScalar k)

def tgtAxis (P : Palette k I) (W : ℕ) :
    (arrays P W 0).Limit (piece k 0 0) ≃ DR.Hochschild.axis P .even (W:ℤ) :=
  (arrays P W 0).changeEquiv (asScalar k)

def srcUnit (x : Weight.Pos k I W 1) : (vectors k I W 0).Limit (piece k 0 0) :=
  (vectors k I W 0).pureSection (fun m => Weight.window k I W 1 m x)
    (fun _ _ _ => rfl) (unitForm k 0)

def tgtUnit (x : Pos P .even (W:ℤ) 1) : (arrays P W 0).Limit (piece k 0 0) :=
  (arrays P W 0).pureSection (fun m => IntervalQuotient.cut P .even (W:ℤ) 1 m x)
    (fun _ _ _ => rfl) (unitForm k 0)

omit [Fintype I] in
theorem srcUnit_chart (x : Weight.Pos k I W 1) :
    srcAxis k I W (srcUnit x) = DR.Vectors.chart k I W x := by
  apply Subtype.ext
  funext m
  apply (TensorProduct.rid k (Weight.Trunc k I W 1 m)).injective
  rw [DR.Vectors.chart_at]
  change TensorProduct.rid k (Weight.Trunc k I W 1 m)
    ((asScalar k).toLinearMap.lTensor _ (Weight.window k I W 1 m x ⊗ₜ[k] unitForm k 0)) = _
  rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,LinearEquiv.coe_coe,
    asScalar_one _ rfl,one_smul]

theorem tgtUnit_chart [CharZero k] (x : Pos P .even (W:ℤ) 1) :
    tgtAxis P W (tgtUnit x) = DR.Hochschild.chart P .even (W:ℤ) x := by
  apply Subtype.ext
  funext m
  apply (TensorProduct.rid k (Trunc P .even (W:ℤ) 1 m)).injective
  rw [DR.Hochschild.chart_at]
  change TensorProduct.rid k (Trunc P .even (W:ℤ) 1 m)
    ((asScalar k).toLinearMap.lTensor _ (IntervalQuotient.cut P .even (W:ℤ) 1 m x ⊗ₜ[k] unitForm k 0)) = _
  rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,LinearEquiv.coe_coe,
    asScalar_one _ rfl,one_smul]

variable [CharZero k] (o : Weight.Labels I)

theorem srcUnit_law (x : Weight.Pos k I W 1) :
    Weight.Point o W x.val ↔ DR.Vectors.law o (srcAxis k I W (srcUnit x)) := by
  rw [srcUnit_chart]
  exact DR.Vectors.vertex o x

theorem tgtUnit_law (x : Pos P .even (W:ℤ) 1) :
    MC P .even (W:ℤ) x.val ↔ DR.Hochschild.law (tgtAxis P W (tgtUnit x)) := by
  rw [tgtUnit_chart]
  exact DR.Hochschild.vertex x

#print axioms srcUnit_chart
#print axioms tgtUnit_chart
#print axioms srcUnit_law
#print axioms tgtUnit_law
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
