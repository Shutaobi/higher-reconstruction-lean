import HigherReconstruction.D5GeoCompletedChartSectionHom
import HigherReconstruction.D5GeoCompletedChartLinear

/-! Both affine pullbacks of the original generator are tilting.
On every original coefficient, not just on the projector, the
two section-ring identifications agree with the two functor maps.
No tilting or endomorphism presentation of either pullback is given. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open CategoryTheory Cech Generation
open scoped TensorProduct
universe u v₀ v₁ v₂
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8200
attribute [local instance high] Algebra.toModule
variable {B O U D R : Type u} [CommRing B] [CommRing O] [CommRing U] [CommRing D]
  [CommRing R] [Algebra B O] [Algebra B U] [Algebra O D] [Algebra D R] [Algebra U R]
  [Module.Flat D R]
  {Γ E : Type u} [Ring Γ] [Algebra B Γ] [Algebra U Γ] [IsScalarTower B U Γ]
  [Ring E] [Algebra B E] [Algebra U E] [IsScalarTower B U E]
  [Algebra D (O ⊗[B] Γ)] [IsScalarTower O D (O ⊗[B] Γ)]
  [Algebra D (O ⊗[B] E)] [IsScalarTower O D (O ⊗[B] E)]
  {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
  [∀ n, Module U (M n)] [∀ n, IsScalarTower B U (M n)]
  [∀ n, Module D (O ⊗[B] M n)] [∀ n, IsScalarTower O D (O ⊗[B] M n)]
  (L : Square B O U D R) (hΓ : Original L Γ) (hE : Original L E)
  (i : Γ →ₐ[U] E) (hM : ∀ n, Original L (M n))
  (d₀ : E →ₗ[U] M 0) (d : ∀ n, M n →ₗ[U] M (n+1))
local notation "J" => (diskAugment L hΓ hE i)
local notation "G₀" => (diskRestriction L hE (hM 0) d₀)
local notation "G" => (fun n => diskRestriction L (hM n) (hM (n+1)) (d n))
local notation "N" => (fun n => O ⊗[B] M n)
local notation "N'" => (fun n => R ⊗[D] (O ⊗[B] M n))
variable {C₀ : Type v₀} {C₁ : Type v₁} {C₂ : Type v₂}
  [Category.{u} C₀] [Category.{u} C₁] [Category.{u} C₂]
  [Preadditive C₀] [Preadditive C₁] [Preadditive C₂]
  [Linear B C₀] [Linear D C₁] [Linear R C₂]
  {S : ℤ → C₀ ⥤ C₀} {T : ℤ → C₁ ⥤ C₁} {V : ℤ → C₂ ⥤ C₂}
  {F : C₀ ⥤ C₁} {Q : C₁ ⥤ C₀} [Q.ReflectsIsomorphisms]
  {P : C₁ ⥤ C₂} {W : C₂ ⥤ C₁} [W.ReflectsIsomorphisms]

theorem tilting_on_charts
    (ac : Augmented (i.restrictScalars B).toLinearMap (d₀.restrictScalars B)
      (fun n => (d n).restrictScalars B))
    (bound : Bounded M) (flat : ∀ n, Module.Flat B (M n))
    (a : F ⊣ Q) (b : P ⊣ W)
    (s : ∀ n, T n ⋙ Q ≅ Q ⋙ S n) (t : ∀ n, V n ⋙ W ≅ W ⋙ T n)
    {X : C₀} (gen : Detects S X) (original : Γ ≃ₐ[B] End X)
    (disk : LocalRead («N»:=N) T (F.obj X) G₀ G)
    (germ : LocalRead («N»:=N') V (P.obj (F.obj X)) ((G₀).baseChange R)
      (fun n => (G n).baseChange R))
    (cd : ∀ x : Γ, disk.entry (F.map (original x)) = (1:O) ⊗ₜ[B] i x)
    (cg : ∀ f : End (F.obj X), germ.entry (P.map f) = (1:R) ⊗ₜ[D] disk.entry f) :
    Tilts T (F.obj X) ∧ Tilts V (P.obj (F.obj X)) ∧
    ∃ (e : O ⊗[B] Γ ≃ₐ[D] End (F.obj X))
      (q : R ⊗[D] (O ⊗[B] Γ) ≃ₐ[R] End (P.obj (F.obj X))),
      (∀ x : Γ, e ((1:O) ⊗ₜ[B] x) = F.map (original x)) ∧
      (∀ y : O ⊗[B] Γ, q ((1:R) ⊗ₜ[D] y) = P.map (e y)) ∧
      (∀ y, disk.entry (e y) = J y) ∧ (∀ z, germ.entry (q z) = base R J z) := by
  have hd := Cech.recast (B:=B) (D:=D) (M:=M) (i:=i.restrictScalars B)
    (d₀:=d₀.restrictScalars B) (d:=fun n => (d n).restrictScalars B)
    (j:=J) (g₀:=G₀) (g:=G) O ac bound flat (same_complex L hΓ hE i hM d₀ d)
  have hg : Augmented (M:=N') (base R J).toLinearMap ((G₀).baseChange R)
      (fun n => (G n).baseChange R) := by
    have ok := Cech.complete R hd
    exact ⟨ok.inject,ok.zero,ok.one,ok.higher⟩
  obtain ⟨gd,gg⟩ := Generation.twice a b s t gen
  refine ⟨disk.tilts_here hd gd,germ.tilts_here hg gg,
    disk.fromSections hd,germ.fromSections hg,?_,?_,
    disk.fromSections_apply hd,germ.fromSections_apply hg⟩
  · intro x
    apply disk.marked_original hd
    rw [cd,diskAugment_tmul]
  · intro y
    apply germ.marked_original hg
    rw [cg,disk.fromSections_apply,base_tmul]

#print axioms tilting_on_charts
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
