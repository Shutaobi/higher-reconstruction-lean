import HigherReconstruction.GPColumns

/-!
# Kernel, surjectivity and functoriality of time specialization on Hom
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    {m n p : ℕ} {f : S}
set_option maxHeartbeats 1000000



namespace Disk
variable (D : Disk K S T)

theorem onHom_onto (m n : ℕ) : Function.Surjective (D.onHom m n) := by
  intro v
  choose w hw using fun i => D.onFree_onto n (v (unit T i))
  refine ⟨column w,by_columns ?_⟩
  intro i
  rw [onHom_unit,column_at,hw]

theorem onHom_smul (m n : ℕ) (s : S) (u : (Fin m → S) →ₗ[S] (Fin n → S)) :
    D.onHom m n (s • u) = D.φ s • D.onHom m n u := by
  apply by_columns
  intro i
  rw [onHom_unit,LinearMap.smul_apply,onFree_smul,LinearMap.smul_apply,onHom_unit]

theorem onHom_ker (m n : ℕ) (u : (Fin m → S) →ₗ[S] (Fin n → S)) :
    D.onHom m n u = 0 ↔ ∃ v, D.t • v = u := by
  constructor
  · intro h
    have div (i : Fin m) : ∃ y, D.t • y = u (unit S i) := by
      apply (D.onFree_ker n _).mp
      rw [←onHom_unit,h,LinearMap.zero_apply]
    choose w hw using div
    refine ⟨column w,by_columns ?_⟩
    intro i
    rw [LinearMap.smul_apply,column_at,hw]
  · rintro ⟨v,rfl⟩
    rw [onHom_smul,D.kill,zero_smul]

theorem onHom_inj (m n : ℕ) :
    Function.Injective (fun u : (Fin m → S) →ₗ[S] (Fin n → S) => D.t • u) := by
  intro u v h
  apply LinearMap.ext
  intro x
  exact D.onFree_inj n (LinearMap.congr_fun h x)

theorem onHom_comp (m n p : ℕ) (v : (Fin n → S) →ₗ[S] (Fin p → S))
    (u : (Fin m → S) →ₗ[S] (Fin n → S)) :
    D.onHom m p (v.comp u) = (D.onHom n p v).comp (D.onHom m n u) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := D.onFree_onto m x
  rw [LinearMap.comp_apply,onHom_apply,onHom_apply,onHom_apply,LinearMap.comp_apply]

theorem onHom_id (m : ℕ) : D.onHom m m LinearMap.id = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := D.onFree_onto m x
  rw [onHom_apply,LinearMap.id_apply,LinearMap.id_apply]

#print axioms onHom_onto
#print axioms onHom_ker
#print axioms onHom_comp

end Disk

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

