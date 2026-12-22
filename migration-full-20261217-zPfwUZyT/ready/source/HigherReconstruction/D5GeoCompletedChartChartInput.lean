import HigherReconstruction.D5GeoCompletedChartCartanTilts
import HigherReconstruction.D5GeoCompletedChartFlat

/-! The original Čech input on flat affine intersections. Derive
the bounded flat augmentation needed for both subsequent changes
of scalars. No exactness or flatness of the augmentation terms is
assumed; these are endomorphisms of the given restricted bundle. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open CategoryTheory Cech Generation
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7000
attribute [local instance high] Algebra.toModule
variable {B U : Type u} [CommRing B] [CommRing U] [Algebra B U]
  {Γ : Type u} [Ring Γ] [Algebra B Γ] [Algebra U Γ] [IsScalarTower B U Γ]
  {m : ℕ} (A H : Finset (Fin m) → Type u)
  [∀ s, CommRing (A s)] [∀ s, Algebra B (A s)] [∀ s, Algebra U (A s)]
  [∀ s, AddCommGroup (H s)] [∀ s, Module (A s) (H s)]
  [∀ s, Module B (H s)] [∀ s, IsScalarTower B (A s) (H s)]
  [∀ s, Module U (H s)] [∀ s, IsScalarTower U (A s) (H s)]
  [∀ s, IsScalarTower B U (H s)]
  (read : ∀ s : Intersection m 0, Γ →ₐ[U] Module.End (A s.val) (H s.val))
  (ρ : StrictRestrictions (B:=U) (E:=(fun s : Finset (Fin m) => Module.End (A s) (H s))))
  {C : Type v} [Category.{u} C] [Preadditive C] [Linear B C]
  {S : ℤ → C ⥤ C} {X : C}
local notation "E" => (fun s : Finset (Fin m) => Module.End (A s) (H s))
local notation "M" => (fun n : ℕ => (Slots (fun s : Finset (Fin m) => Module.End (A s) (H s)) (n+1)))
local notation "i" => (augmentationAlg (fun s : Finset (Fin m) => Module.End (A s) (H s)) read)
local notation "d₀" => (Cech.delta ρ.edges 0)
local notation "d" => (fun n => Cech.delta ρ.edges (n+1))

theorem original_charts
    (flat : ∀ s : Finset (Fin m), s.Nonempty → Module.Flat B (A s))
    (fin : ∀ s : Finset (Fin m), s.Nonempty → Module.Finite (A s) (H s))
    (proj : ∀ s : Finset (Fin m), s.Nonempty → Module.Projective (A s) (H s))
    (tilt : Tilts S X) (original : Γ ≃ₐ[B] End X)
    (g : LocalRead («N»:=M) S X ((d₀).restrictScalars B)
      (fun n => (d n).restrictScalars B))
    (coefficient : ∀ x j, g.entry (original x) j = read j x) :
    Augmented («M»:=M) ((i).restrictScalars B).toLinearMap
      ((d₀).restrictScalars B) (fun n => (d n).restrictScalars B) ∧
    Bounded M ∧ ∀ n, Module.Flat B (M n) :=
  ⟨Generation.LocalRead.on_original read ρ g tilt original coefficient,
    positive_bounded m E,
    positive_end_flat E A H flat fin proj (fun _ _ => LinearEquiv.refl B _)⟩

#print axioms original_charts
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
