import HigherReconstruction.D5GeoCompletedChartUnitOnPull
import HigherReconstruction.D5GeoCompletedChartSectionInsert

/-! Read the structural sections on the very same twice-pulled generator
as in the original Čech endomorphism comparison. No fresh splitter is
chosen at either changed object. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open CategoryTheory
open scoped TensorProduct
universe u v₀ v₁ v₂
set_option maxHeartbeats 1050000
set_option maxRecDepth 7500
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
local notation "V" => ((1:R) ⊗ₜ[D] ((1:O) ⊗ₜ[B] p))
local notation "G" => (R ⊗[D] (O ⊗[B] Γ))
local notation "N" => (R × (UnitLine.residualSections R T : Type u))

include split marked fe fq in
theorem tensor_section (glob : Function.Bijective (algebraMap R (End (P.obj (F.obj L))))) :
    let h : J ≫ T = 𝟙 (P.obj (F.obj L)) :=
      (tensor_unit F P original e q fe fq j r split p marked glob).1
    let ρ := UnitLine.sectionAction J T h glob q
    let ι := UnitLine.sectionInsert J T h glob q
    (∀ z : N, ρ V z = (z.1,0)) ∧
    (∀ a : G, ι (ρ a (1,0)) = a*V) ∧
    (∀ a : G, (∃ z : N, ι z = a) ↔ a*V = a) := by
  dsimp only
  let U := tensor_unit F P original e q fe fq j r split p marked glob
  exact ⟨UnitLine.action_marked J T U.1 glob q V U.2.1,
    UnitLine.read_on_column J T U.1 glob q V U.2.1,
    UnitLine.column_image J T U.1 glob q V U.2.1⟩

#print axioms tensor_section
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
