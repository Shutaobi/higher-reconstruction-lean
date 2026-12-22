import HigherReconstruction.D5GeoCompletedChartSectionHom
import HigherReconstruction.D5GeoCechSquare

/-! Derive exactness of the actual augmented ordered complex from
the original tilting input and ordinary Čech comparison, not a
second independent exactness assumption. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Generation.LocalRead
open CategoryTheory Cech
universe u v
set_option maxHeartbeats 900000
set_option maxRecDepth 6800

variable {B : Type u} [CommRing B]

theorem exact_of_coh {P Q L : Type u}
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup L]
    [Module B P] [Module B Q] [Module B L]
    {f : P →ₗ[B] Q} {g : Q →ₗ[B] L} (zero : ∀ x, g (f x) = 0)
    (h : Subsingleton (Coh f g)) : Function.Exact f g := by
  intro y
  constructor
  · intro hy
    let z : LinearMap.ker g := ⟨y,hy⟩
    have hz : (Submodule.Quotient.mk z : Coh f g) = 0 := h.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp hz
  · rintro ⟨x,rfl⟩
    exact zero x

variable {Y Γ : Type u} [Ring Y] [Algebra B Y] [Ring Γ] [Algebra B Γ]
  {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module B (N n)]
  {C : Type v} [Category.{u} C] [Preadditive C] [Linear B C]
  {T : ℤ → C ⥤ C} {X : C}
  {d₀ : Y →ₗ[B] N 0} {d : ∀ n, N n →ₗ[B] N (n+1)}

theorem original_exact (c : LocalRead T X d₀ d) (tilt : Tilts T X)
    (a : Γ ≃ₐ[B] End X) (i : Γ →ₐ[B] Y)
    (coefficient : ∀ x, c.entry (a x) = i x)
    (sq₀ : ∀ x, d 0 (d₀ x) = 0) (sq : ∀ n x, d (n+1) (d n x) = 0) :
    Augmented (M:=N) i.toLinearMap d₀ d := by
  have h : ∀ n, Subsingleton (positive d₀ d n) := fun n =>
    (Equiv.subsingleton_congr (c.higher n)).mp (tilt.2 _ (by omega))
  refine ⟨?_,?_,exact_of_coh sq₀ (h 0),
    fun n => exact_of_coh (sq n) (h (n+1))⟩
  · intro x y he
    apply a.injective
    apply c.separated
    rw [coefficient,coefficient]
    exact he
  · intro y
    rw [c.glue]
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := a.surjective v
      exact ⟨x,(coefficient x).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨a x,coefficient x⟩

#print axioms exact_of_coh
#print axioms original_exact

section
attribute [local instance high] Algebra.toModule
variable {U : Type u} [CommRing U] [Algebra B U]
  [Algebra U Γ] [IsScalarTower B U Γ]
  {m : ℕ} {E : Finset (Fin m) → Type u}
  [∀ s, Ring (E s)] [∀ s, Algebra B (E s)] [∀ s, Algebra U (E s)]
  [∀ s, IsScalarTower B U (E s)]
  (read : ∀ s : Intersection m 0, Γ →ₐ[U] E s.val)
  (ρ : StrictRestrictions (B:=U) (E:=E))

theorem on_original
    (c : LocalRead (N:=fun n => Slots E (n+1)) T X
      ((Cech.delta ρ.edges 0).restrictScalars B)
      (fun n => (Cech.delta ρ.edges (n+1)).restrictScalars B))
    (tilt : Tilts T X) (a : Γ ≃ₐ[B] End X)
    (coefficient : ∀ x s, c.entry (a x) s = read s x) :
    Augmented (M:=fun n => Slots E (n+1))
      ((augmentationAlg E read).restrictScalars B).toLinearMap
      ((Cech.delta ρ.edges 0).restrictScalars B)
      (fun n => (Cech.delta ρ.edges (n+1)).restrictScalars B) := by
  refine c.original_exact tilt a _ (fun x => funext (coefficient x)) ?_ ?_
  · exact fun x => LinearMap.congr_fun (ρ.delta_square 0) x
  · exact fun n x => LinearMap.congr_fun (ρ.delta_square (n+1)) x

#print axioms on_original
end
end HigherReconstruction.D5Contact.Formal.Geometry.Generation.LocalRead
