import HigherReconstruction.DiagonalGroundContraction

/-!
# Chain inverse modulo boundaries over a field

The off-diagonal block of the contracting homotopy of Cone(f) gives
the reverse chain map. This requires neither boundedness nor a choice
of finite-dimensional representatives.
-/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] {n m t : ℤ}
    {C D E F : Cochain.{u,v} k}

open DiagonalTriangle DiagonalEnriched DiagonalDGA.Ground

def fixed (f : Chain C C) (n : ℤ) : Submodule k (C.X n) :=
  (boundaries C n).comap (f.app n - LinearMap.id)

def trivialOnH (f : Chain C C) : Prop :=
  ∀ n (x : C.X n), C.d n x=0 → x ∈ fixed f n

theorem fixed_iff (f : Chain C C) (x : C.X n) :
    x ∈ fixed f n ↔ f.app n x - x ∈ boundaries C n := Iff.rfl

theorem fixed_boundary (f : Chain C C) (x : C.X n) : C.d n x ∈ fixed f (n+1) := by
  rw [fixed_iff,boundary_at]
  exact ⟨f.app n x - x,by rw [map_sub,f.comm]⟩

variable (f : Chain C D)

def reversePlaced (m n : ℤ) (e : m+1=n) : D.X n →ₗ[k] C.X n := by
  subst n
  exact (LinearMap.snd k (D.X m) (C.X (m+1))).comp
    ((primitive (mappingCone f) m).comp (LinearMap.inl k (D.X (m+1)) (C.X (m+1+1))))

def reverseAt (n : ℤ) : D.X n →ₗ[k] C.X n := reversePlaced f (n-1) n (by omega)

theorem reverseAt_eq (n : ℤ) (y : D.X (n+1)) :
    reverseAt f (n+1) y = (primitive (mappingCone f) n (y,0)).2 := by
  suffices ∀ m, ∀ h : m+1=n+1, reversePlaced f m (n+1) h y =
      (primitive (mappingCone f) n (y,0)).2 from this _ _
  intro m h
  obtain rfl : m=n := by omega
  rfl

theorem contract_pair (hf : Quasi f) (n : ℤ) (y : D.X (n+1)) :
    let w := primitive (mappingCone f) n (y,0)
    (show (mappingCone f).X (n+1) from (D.d n w.1 + f.app (n+1) w.2,-C.d (n+1) w.2)) +
      primitive (mappingCone f) (n+1) (D.d (n+1) y,0) = (y,0) := by
  have h := contract (mappingCone f) (acyclic_cone _ hf) n (y,0)
  have e : (mappingCone f).d (n+1) (y,0) = (D.d (n+1) y,0) := by
    change (D.d (n+1) y + f.app (n+1+1) 0,-C.d (n+1+1) 0) = _
    rw [map_zero,add_zero,map_zero,neg_zero]
  rw [e] at h
  exact h

def reverse (hf : Quasi f) : Chain D C where
  app := reverseAt f
  comm n y := by
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
    rw [reverseAt_eq,reverseAt_eq]
    exact neg_add_eq_zero.mp (congrArg Prod.snd (contract_pair f hf m y))

theorem fixed_target (hf : Quasi f) : trivialOnH (f.comp (reverse f hf)) := by
  intro n y hy
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  have h := contract_pair f hf m y
  rw [hy,show ((0,0) : (mappingCone f).X (m+1+1)) = 0 from rfl,map_zero] at h
  let w := primitive (mappingCone f) m (y,0)
  have e : D.d m w.1 + f.app (m+1) w.2 = y :=
    (add_zero _).symm.trans (congrArg Prod.fst h)
  rw [fixed_iff,boundary_at]
  refine ⟨-w.1,?_⟩
  change D.d m (-w.1) = f.app (m+1) (reverseAt f (m+1) y) - y
  rw [map_neg,reverseAt_eq]
  apply eq_sub_iff_add_eq.mpr
  exact (congrArg (fun z => -(D.d m w.1) + z) e.symm).trans (neg_add_cancel_left _ _)

theorem fixed_source (hf : Quasi f) : trivialOnH ((reverse f hf).comp f) := by
  intro n x hx
  rw [fixed_iff]
  apply boundary_detect f hf
  · rw [map_sub,Chain.comm,hx,map_zero,sub_zero]
  · rw [map_sub]
    exact (fixed_iff _ _).mp (fixed_target f hf n (f.app n x) (by rw [f.comm,hx,map_zero]))

#print axioms reverse
#print axioms fixed_source
#print axioms fixed_target
end
end HigherReconstruction.DiagonalTensor
