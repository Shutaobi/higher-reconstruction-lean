import HigherReconstruction.IACut

/-!
# The exact central cut of a third kernel uses saturation of the preceding image
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 22000
variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    {t : R} {ρ : A →+* B}


namespace Cut
variable {n m l : ℕ} (h : Cut t ρ)
    (f : (Fin n → A) →ₗ[A] (Fin m → A)) (g : (Fin m → A) →ₗ[A] (Fin l → A))
    {f₀ : (Fin n → B) →ₗ[B] (Fin m → B)}
    (comm : ∀ x, f₀ (cols ρ n x) = cols ρ m (f x))

def restrict (comm : ∀ x, f₀ (cols ρ n x) = cols ρ m (f x)) :
    LinearMap.ker f →ₛₗ[ρ] LinearMap.ker f₀ :=
  ((cols ρ n).comp (LinearMap.ker f).subtype).codRestrict _ fun x => by
    change f₀ (cols ρ n x.val) = 0
    rw [comm,show f x.val = 0 from x.property,map_zero]

include h

theorem restrict_ker (x : LinearMap.ker f) :
    restrict f comm x = 0 ↔ ∃ y, t • y = x := by
  change (⟨cols ρ n x.val,_⟩ : LinearMap.ker f₀) = 0 ↔ _
  constructor
  · intro e
    obtain ⟨a,ha⟩ := (h.ker_cols x.val).mp (congrArg Subtype.val e)
    have he : t • f a = 0 := by
      rw [←f.map_smul_of_tower,ha]
      exact x.property
    exact ⟨⟨a,h.reg_cols _ he⟩,Subtype.ext ha⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext ((h.ker_cols _).mpr ⟨y.val,rfl⟩)

theorem restrict_surj (e : ∀ y, g y = 0 ↔ ∃ x, f x = y) :
    Function.Surjective (restrict f comm) := by
  intro y
  obtain ⟨x,hx⟩ := h.onto_cols y.val
  have hz : cols ρ m (f x) = 0 := by
    rw [←comm,hx]; exact y.property
  obtain ⟨a,ha⟩ := (h.ker_cols _).mp hz
  have he : t • g a = 0 := by
    rw [←g.map_smul_of_tower,ha]
    exact (e _).mpr ⟨x,rfl⟩
  obtain ⟨b,hb⟩ := (e a).mp (h.reg_cols _ he)
  have hk : f (x - t • b) = 0 := by rw [map_sub,f.map_smul_of_tower,hb,ha,sub_self]
  refine ⟨⟨x - t • b,hk⟩,Subtype.ext ?_⟩
  change cols ρ n (x - t • b) = y.val
  rw [map_sub,hx,(h.ker_cols _).mpr ⟨b,rfl⟩,sub_zero]

#print axioms restrict_ker
#print axioms restrict_surj
end Cut

end HigherReconstruction.FiniteQuotient.Central

