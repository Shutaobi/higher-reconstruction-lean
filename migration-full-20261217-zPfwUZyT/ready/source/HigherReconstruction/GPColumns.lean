import HigherReconstruction.GPDisk

/-!
# Entries in a finite free chart and their reduction
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
universe u
variable {K S T : Type u} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    {m n p : ℕ} {f : S}
set_option maxHeartbeats 1000000



namespace Disk
variable (D : Disk K S T)

def unit (S : Type u) [CommRing S] (i : Fin m) : Fin m → S := Pi.single i 1

def column (w : Fin m → Fin n → S) : (Fin m → S) →ₗ[S] (Fin n → S) where
  toFun x := ∑ i, x i • w i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,Finset.smul_sum]

theorem column_at (w : Fin m → Fin n → S) (i : Fin m) : column w (unit S i) = w i := by
  change (∑ j, unit S i j • w j) = _
  rw [Finset.sum_eq_single i]
  · simp [unit]
  · intro j _ h; simp [unit,Pi.single_eq_of_ne h]
  · simp

theorem spread (x : Fin m → S) : ∑ i, x i • unit S i = x := by
  apply Eq.trans _ (Finset.univ_sum_single x)
  apply Finset.sum_congr rfl
  intro i _
  funext j
  by_cases h : j = i
  · subst j;simp [unit]
  · simp [unit,Pi.single_eq_of_ne h]

theorem recover (u : (Fin m → S) →ₗ[S] (Fin n → S)) (x : Fin m → S) :
    u x = ∑ i, x i • u (unit S i) := by
  conv => lhs; rw [←spread x]
  simp only [map_sum,map_smul]

theorem by_columns {u v : (Fin m → S) →ₗ[S] (Fin n → S)}
    (h : ∀ i, u (unit S i) = v (unit S i)) : u = v := by
  apply LinearMap.ext
  intro x
  rw [recover u,recover v]
  exact Finset.sum_congr rfl (fun i _ => congrArg (x i • ·) (h i))

def onHom (m n : ℕ) : ((Fin m → S) →ₗ[S] (Fin n → S)) →ₗ[K]
    ((Fin m → T) →ₗ[T] (Fin n → T)) where
  toFun u := column (fun i => D.onFree n (u (unit S i)))
  map_add' u v := by
    apply by_columns
    intro i
    simp only [column_at,LinearMap.add_apply,map_add]
  map_smul' a u := by
    apply by_columns
    intro i
    simp only [column_at,LinearMap.smul_apply,map_smul,RingHom.id_apply]

theorem onHom_unit (m n : ℕ) (u : (Fin m → S) →ₗ[S] (Fin n → S)) (i : Fin m) :
    D.onHom m n u (unit T i) = D.onFree n (u (unit S i)) :=
  column_at (fun j => D.onFree n (u (unit S j))) i

theorem onHom_apply (m n : ℕ) (u : (Fin m → S) →ₗ[S] (Fin n → S)) (v : Fin m → S) :
    D.onHom m n u (D.onFree m v) = D.onFree n (u v) := by
  rw [recover (D.onHom m n u),recover u,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [onHom_unit,onFree_smul,onFree_apply]

#print axioms onHom_apply

end Disk

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

