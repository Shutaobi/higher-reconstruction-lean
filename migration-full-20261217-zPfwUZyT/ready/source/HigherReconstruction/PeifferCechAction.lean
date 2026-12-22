import HigherReconstruction.PeifferSlots
import HigherReconstruction.PeifferFiniteLength
import HigherReconstruction.PeifferChart

/-! # The geometric T-action and m-torsion on the actual Čech quotient

T and O=k[[t]] are not identified. On each finite denominator layer,
the full m-power annihilator follows by finite-dimensionality and
Nakayama. Neither H¹ as a separate space nor its torsion is supplied.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual
open PowerSeries Parameter IsLocalRing
universe u
variable {k R T : Type u} [Field k] [Ring R] [Algebra (O k) R]
  [Algebra k R] [IsScalarTower k (O k) R]
  [CommRing T] [Algebra T R] [Algebra k T] [IsScalarTower k T R]
namespace Cech


def act (a : T) : Principal k R →ₗ[O k] Principal k R :=
  onPrincipal (LinearMap.mulLeft (O k) (algebraMap T R a))

omit [Algebra k T] [IsScalarTower k T R] [Algebra k R] [IsScalarTower k (O k) R] in
theorem act_slot (a : T) (n : ℕ) (x : R) :
    act (k:=k) (R:=R) a (slot (k:=k) n x) = slot (k:=k) n (a • x) := by
  rw [act,slot_apply,Algebra.smul_def]
  rfl

def base (k R T : Type u) [Field k] [Ring R] [Algebra (O k) R]
    [CommRing T] [Algebra T R] : Module T (Principal k R) where
  smul a := act (k:=k) (R:=R) a
  smul_zero a := map_zero (act (k:=k) (R:=R) a)
  smul_add a x y := map_add (act (k:=k) (R:=R) a) x y
  one_smul x := by
    obtain ⟨n,a,rfl⟩ := slot_rep x
    exact (act_slot (k:=k) (1:T) n a).trans (by rw [one_smul])
  mul_smul r s x := by
    obtain ⟨n,a,rfl⟩ := slot_rep x
    change act (k:=k) (R:=R) (r*s) (slot (k:=k) n a) = act (k:=k) (R:=R) r (act (k:=k) (R:=R) s (slot (k:=k) n a))
    rw [act_slot,act_slot,act_slot,mul_smul]
  zero_smul x := by
    obtain ⟨n,a,rfl⟩ := slot_rep x
    exact (act_slot (k:=k) (0:T) n a).trans (by rw [zero_smul,map_zero])
  add_smul r s x := by
    obtain ⟨n,a,rfl⟩ := slot_rep x
    change act (k:=k) (R:=R) (r+s) (slot (k:=k) n a) = act (k:=k) (R:=R) r (slot (k:=k) n a) + act (k:=k) (R:=R) s (slot (k:=k) n a)
    rw [act_slot,act_slot,act_slot,add_smul,map_add]

attribute [local instance 5] base

theorem tower : IsScalarTower k T (Principal k R) := by
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  obtain ⟨n,a,rfl⟩ := slot_rep x
  change act (k:=k) (R:=R) (algebraMap k T c) (slot (k:=k) n a) = _
  rw [act_slot,IsScalarTower.algebraMap_smul,slot_smul]

attribute [local instance 5] tower

def atLevel (T : Type u) [CommRing T] [Algebra T R] (n : ℕ) :
    R →ₗ[T] Principal k R where
  toFun x := slot (k:=k) n x
  map_add' x y := map_add (slot (k:=k) n) x y
  map_smul' c x := by
    change slot (k:=k) n (c • x) = act (k:=k) (R:=R) c (slot (k:=k) n x)
    exact (act_slot (k:=k) c n x).symm

def left (T : Type u) [CommRing T] [Algebra T R] (a : R) :
    Principal k R →ₗ[T] Principal k R where
  toFun := onPrincipal (LinearMap.mulLeft (O k) a)
  map_add' x y := map_add (onPrincipal (k:=k) (LinearMap.mulLeft (O k) a)) x y
  map_smul' c x := by
    obtain ⟨n,r,rfl⟩ := slot_rep x
    let f := onPrincipal (k:=k) (LinearMap.mulLeft (O k) a)
    change f (act (k:=k) (R:=R) c (slot (k:=k) n r)) = act (k:=k) (R:=R) c (f (slot (k:=k) n r))
    dsimp only [f]
    rw [act_slot,slot_apply,slot_apply,act_slot]
    exact congrArg (slot (k:=k) n) (mul_smul_comm c a r)

def right (T : Type u) [CommRing T] [Algebra T R] (a : R) :
    Principal k R →ₗ[T] Principal k R where
  toFun := onPrincipal (LinearMap.mulRight (O k) a)
  map_add' x y := map_add (onPrincipal (k:=k) (LinearMap.mulRight (O k) a)) x y
  map_smul' c x := by
    obtain ⟨n,r,rfl⟩ := slot_rep x
    let f := onPrincipal (k:=k) (LinearMap.mulRight (O k) a)
    change f (act (k:=k) (R:=R) c (slot (k:=k) n r)) = act (k:=k) (R:=R) c (f (slot (k:=k) n r))
    dsimp only [f]
    rw [act_slot,slot_apply,slot_apply,act_slot]
    exact congrArg (slot (k:=k) n) (smul_mul_assoc c r a)

variable [Module.Finite (O k) R]

omit [Algebra k R] [IsScalarTower k (O k) R] in
theorem finite_level (n : ℕ) : Module.Finite k (LinearMap.range (slot (k:=k) (R:=R) n)) := by
  have ann (v : LinearMap.range (slot (k:=k) (R:=R) n)) : (X : O k)^n • v = 0 := by
    obtain ⟨_,x,rfl⟩ := v
    apply Subtype.ext
    change (X : O k)^n • slot (k:=k) n x = 0
    rw [← map_smul,Algebra.smul_def,map_pow]
    simpa [slot_zero] using (slot_scale (k:=k) 0 n x)
  exact Series.bounded_finite n ann

variable [IsLocalRing T]

theorem torsion : Matlis.Torsion (maximalIdeal T) (Principal k R) := by
  intro v
  obtain ⟨n,x,rfl⟩ := slot_rep v
  let U := LinearMap.range (atLevel (k:=k) (R:=R) T n)
  haveI : Module.Finite k U := finite_level (k:=k) (R:=R) n
  obtain ⟨m,hm⟩ := Series.finite_nil k (V:=U) (maximalIdeal T) (maximalIdeal_le_jacobson ⊥)
  exact ⟨m,fun c hc => congrArg Subtype.val (hm ⟨_,x,rfl⟩ c hc)⟩

def actual (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    Chart k R where
  T := T
  residue := res
  H := Principal k R
  torsion := torsion
  lhs := left T
  rhs := right T
  cech := LinearEquiv.refl k _
  cleft _ _ := rfl
  cright _ _ := rfl

#print axioms finite_level
#print axioms torsion
#print axioms actual
end Cech
end HigherReconstruction.ResidueDual

