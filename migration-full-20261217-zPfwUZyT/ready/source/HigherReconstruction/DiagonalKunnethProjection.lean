import HigherReconstruction.DiagonalKunnethFrame
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Splitting a cochain over a field, with a genuine degree −1 homotopy -/
namespace HigherReconstruction.DiagonalTensor
noncomputable section
open DiagonalTower DiagonalWeights
open scoped TensorProduct Classical
universe u v
variable {k : Type u} [Field k] {n m t : ℤ}

theorem innerInverse {V W : Type v} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (f : V →ₗ[k] W) :
    ∃ g : W →ₗ[k] V, ∀ x, f (g (f x)) = f x := by
  obtain ⟨q,hq⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,hp⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.range f).ker_subtype
  refine ⟨q.comp p,fun x => ?_⟩
  have he : p (f x) = f.rangeRestrict x := LinearMap.congr_fun hp (f.rangeRestrict x)
  rw [LinearMap.comp_apply,he]
  exact congrArg Subtype.val (LinearMap.congr_fun hq (f.rangeRestrict x))

variable (C : Cochain.{u,v} k)
def liftD (n : ℤ) := Classical.choose (innerInverse (C.d n))

theorem d_liftD (n : ℤ) (x : C.X n) :
    C.d n (liftD C n (C.d n x)) = C.d n x := Classical.choose_spec (innerInverse (C.d n)) x

def down (n t : ℤ) (e : n+1=t) : C.X t →ₗ[k] C.X n := e ▸ liftD C n
def dUp (n t : ℤ) (e : n+1=t) : C.X n →ₗ[k] C.X t := e ▸ C.d n

def lower (n : ℤ) : C.X n →ₗ[k] C.X n :=
  (dUp C (n-1) n (by omega)).comp (down C (n-1) n (by omega))

theorem lower_eq (n : ℤ) (x : C.X (n+1)) :
    lower C (n+1) x = C.d n (liftD C n x) := by
  suffices ∀ q, q+1=n+1 → ∀ h : q+1=n+1,
      dUp C q (n+1) h (down C q (n+1) h x) = C.d n (liftD C n x) from
    this _ (by omega) _
  intro q eq h
  obtain rfl : q=n := by omega
  rfl

def proj (n : ℤ) := LinearMap.id (R := k) (M := C.X n) - lower C n -
  (liftD C n).comp (C.d n)

theorem proj_eq (n : ℤ) (x : C.X (n+1)) :
    proj C (n+1) x = x - C.d n (liftD C n x) - liftD C (n+1) (C.d (n+1) x) := by
  change x - lower C (n+1) x - _ = _
  rw [lower_eq,LinearMap.comp_apply]

theorem proj_closed (n : ℤ) (x : C.X n) : C.d n (proj C n x) = 0 := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  rw [proj_eq,map_sub,map_sub,C.dd,sub_zero,d_liftD,sub_self]

#print axioms innerInverse
#print axioms proj_closed
end
end HigherReconstruction.DiagonalTensor
