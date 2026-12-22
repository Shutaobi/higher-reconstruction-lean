import HigherReconstruction.D5GeoCompletedChartTiltSquare
import HigherReconstruction.D5GeoCompletedChartChartInput

/-! The two affine pullbacks of the bundle on the actual ordered
projective endomorphism charts. Derive the original augmented
exactness and positive flatness rather than passing either in.
The inferred result type keeps the two LocalRead parameters and
the two restriction laws as arguments; they are exactly the latter
premises of tilting_on_charts, on this ordered projective cover. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open CategoryTheory Cech Generation
open scoped TensorProduct
universe u v₀ v₁ v₂
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8200
attribute [local instance high] Algebra.toModule
variable {B O U D R : Type u} [CommRing B] [CommRing O] [CommRing U] [CommRing D]
  [CommRing R] [Algebra B O] [Algebra B U] [Algebra O D] [Algebra D R] [Algebra U R]
  [Module.Flat D R]
  {Γ : Type u} [Ring Γ] [Algebra B Γ] [Algebra U Γ] [IsScalarTower B U Γ]
  [Algebra D (O ⊗[B] Γ)] [IsScalarTower O D (O ⊗[B] Γ)]
  {m : ℕ} (A H : Finset (Fin m) → Type u)
  [∀ s, CommRing (A s)] [∀ s, Algebra B (A s)] [∀ s, Algebra U (A s)]
  [∀ s, AddCommGroup (H s)] [∀ s, Module (A s) (H s)]
  [∀ s, Module B (H s)] [∀ s, IsScalarTower B (A s) (H s)]
  [∀ s, Module U (H s)] [∀ s, IsScalarTower U (A s) (H s)]
  [∀ s, IsScalarTower B U (H s)]
  [Algebra D (O ⊗[B] (Slots (fun s : Finset (Fin m) => Module.End (A s) (H s)) 0))]
  [IsScalarTower O D (O ⊗[B] (Slots (fun s : Finset (Fin m) => Module.End (A s) (H s)) 0))]
  [∀ n : ℕ, Module D (O ⊗[B] (Slots (fun s : Finset (Fin m) => Module.End (A s) (H s)) (n+1)))]
  [∀ n : ℕ, IsScalarTower O D (O ⊗[B] (Slots (fun s : Finset (Fin m) => Module.End (A s) (H s)) (n+1)))]
  (L : Square B O U D R) (hΓ : Original L Γ)
  (hE : Original L (Slots (fun s : Finset (Fin m) => Module.End (A s) (H s)) 0))
  (hM : ∀ n : ℕ, Original L (Slots (fun s : Finset (Fin m) => Module.End (A s) (H s)) (n+1)))
  (read : ∀ s : Intersection m 0, Γ →ₐ[U] Module.End (A s.val) (H s.val))
  (ρ : StrictRestrictions (B:=U) (E:=(fun s : Finset (Fin m) => Module.End (A s) (H s))))
local notation "E" => (fun s : Finset (Fin m) => Module.End (A s) (H s))
local notation "M" => (fun n : ℕ => (Slots (fun s : Finset (Fin m) => Module.End (A s) (H s)) (n+1)))
local notation "i" => (augmentationAlg (fun s : Finset (Fin m) => Module.End (A s) (H s)) read)
local notation "d₀" => (Cech.delta ρ.edges 0)
local notation "d" => (fun n => Cech.delta ρ.edges (n+1))
variable {C₀ : Type v₀} {C₁ : Type v₁} {C₂ : Type v₂}
  [Category.{u} C₀] [Category.{u} C₁] [Category.{u} C₂]
  [Preadditive C₀] [Preadditive C₁] [Preadditive C₂]
  [Linear B C₀] [Linear D C₁] [Linear R C₂]
  {S : ℤ → C₀ ⥤ C₀} {T : ℤ → C₁ ⥤ C₁} {V : ℤ → C₂ ⥤ C₂}
  {F : C₀ ⥤ C₁} {Q : C₁ ⥤ C₀} [Q.ReflectsIsomorphisms]
  {P : C₁ ⥤ C₂} {W : C₂ ⥤ C₁} [W.ReflectsIsomorphisms]


def with_original_charts
    (flat : ∀ s : Finset (Fin m), s.Nonempty → Module.Flat B (A s))
    (fin : ∀ s : Finset (Fin m), s.Nonempty → Module.Finite (A s) (H s))
    (proj : ∀ s : Finset (Fin m), s.Nonempty → Module.Projective (A s) (H s))
    (a : F ⊣ Q) (b : P ⊣ W)
    (s : ∀ n, T n ⋙ Q ≅ Q ⋙ S n) (t : ∀ n, V n ⋙ W ≅ W ⋙ T n)
    {X : C₀} (tilt : Tilts S X) (original : Γ ≃ₐ[B] End X)
    (g : LocalRead («N»:=M) S X ((d₀).restrictScalars B)
      (fun n => (d n).restrictScalars B))
    (coefficient : ∀ x j, g.entry (original x) j = read j x) :=
  let exact0 := original_charts A H read ρ flat fin proj tilt original g coefficient
  tilting_on_charts (B:=B) (O:=O) (U:=U) (D:=D) (R:=R)
    (Γ:=Γ) («E»:=Slots E 0) («M»:=M)
    (F:=F) (Q:=Q) (P:=P) (W:=W) (S:=S) (T:=T) (V:=V) (X:=X)
    L hΓ hE i hM d₀ d exact0.1 exact0.2.1 exact0.2.2
    a b s t tilt.1 original

#print axioms with_original_charts
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
