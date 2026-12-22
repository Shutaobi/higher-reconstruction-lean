import HigherReconstruction.D5GeoCompletedChartSplitMark
import HigherReconstruction.D5GeoCompletedChartUnitBySplit

/-! Coordinates for the structural line on the
double pullback. The scalar corner on the tensor algebra is forced
by the global functions on the *pulled* line. The conclusion applies
to the two maps supplied by with_original_charts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open CategoryTheory
open scoped TensorProduct
universe u v₀ v₁ v₂
set_option maxHeartbeats 1000000
set_option maxRecDepth 7600
attribute [local instance high] Algebra.toModule
variable {B O D R Γ : Type u} [CommRing B] [CommRing O] [CommRing D] [CommRing R] [Ring Γ]
  [Algebra B O] [Algebra B Γ] [Algebra D (O ⊗[B] Γ)] [Algebra D R]
  {C₀ : Type v₀} {C₁ : Type v₁} {C₂ : Type v₂}
  [Category.{u} C₀] [Category.{u} C₁] [Category.{u} C₂]
  [Preadditive C₀] [Preadditive C₁] [Preadditive C₂]
  [Linear B C₀] [Linear D C₁] [Linear R C₂]
  (F : C₀ ⥤ C₁) (P : C₁ ⥤ C₂) {X L : C₀}
  (original : Γ ≃ₐ[B] End X) (e : O ⊗[B] Γ ≃ₐ[D] End (F.obj X))
  (q : R ⊗[D] (O ⊗[B] Γ) ≃ₐ[R] End (P.obj (F.obj X)))
  (fe : ∀ x : Γ, e ((1:O) ⊗ₜ[B] x) = F.map (original x))
  (fq : ∀ y : O ⊗[B] Γ, q ((1:R) ⊗ₜ[D] y) = P.map (e y))
  (j : L ⟶ X) (r : X ⟶ L) (split : j ≫ r = 𝟙 L)
  (p : Γ) (marked : original p = r ≫ j)
local notation "J" => (P.map (F.map j))
local notation "T" => (P.map (F.map r))
local notation "v" => ((1:R) ⊗ₜ[D] ((1:O) ⊗ₜ[B] p))

include split marked fe fq in
theorem tensor_unit (glob : Function.Bijective (algebraMap R (End (P.obj (F.obj L))))) :
    J ≫ T = 𝟙 (P.obj (F.obj L)) ∧ q v = T ≫ J ∧ v * v = v ∧
    ∀ x : R ⊗[D] (O ⊗[B] Γ), ∃! a : R, v*x*v = a • v := by
  obtain ⟨h,inv,_⟩ := read_splitting F P original e q fe fq j r split p marked
  have hv : q v = T ≫ J := (q.symm_apply_eq.mp inv).symm
  refine ⟨h,hv,?_,?_⟩
  · apply q.injective
    rw [map_mul,hv]
    exact UnitLine.projector J T h
  intro x
  have corner := UnitLine.unit_corner J T h glob (q x)
  let k : End (P.obj (F.obj X)) := T ≫ J
  change ∃! a : R, k * q x * k = a • k at corner
  have hvk : q v = k := hv
  rw [←hvk] at corner
  have iff₀ (a : R) : v*x*v = a • v ↔
      q v * q x * q v = a • q v := by
    rw [←q.injective.eq_iff,map_mul,map_mul,map_smul]
  obtain ⟨a,ha,unique⟩ := corner
  exact ⟨a,(iff₀ a).mpr ha,fun b hb => unique b ((iff₀ b).mp hb)⟩

#print axioms tensor_unit
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
