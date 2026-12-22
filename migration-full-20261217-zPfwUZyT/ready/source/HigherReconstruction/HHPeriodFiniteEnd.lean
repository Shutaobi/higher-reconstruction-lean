import HigherReconstruction.HHPeriodLinearCompletion

/-!
# Finite endomorphism spaces in degree zero

Finiteness here means finite dimension of the actual weight-zero space
over k, not finite total graded endomorphism dimension, finiteness as a
set, or finite-dimensionality of an unspecified proxy. We prove both
invariance under an object isomorphism and the equivalence induced by a
k-linear fully faithful functor.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
open Enriched
variable {O : Type v} (C : Cat.{u} O) {X Y Z T : O}
variable (k : Type u) [Field k] [Enriched k C]

namespace Iso
variable {C}

def conj (a : C.Iso X Y 0) : C.space k X X 0 →ₗ[k] C.space k Y Y 0 where
  toFun x := ⟨C.mul (C.mul a.inv x.val) a.hom,
    C.mul_mem' (C.mul_mem a.cog (show x.val ∈ C.W X X 0 from x.property)) a.grade (by omega)⟩
  map_add' x y := by
    apply Subtype.ext
    change C.mul (C.mul a.inv (x.val+y.val)) a.hom = _
    rw [C.mul_add,C.add_mul]
    rfl
  map_smul' r x := by
    apply Subtype.ext
    change C.mul (C.mul a.inv (r • x.val)) a.hom = _
    rw [smul_right,smul_left]
    rfl

theorem conj_injective (a : C.Iso X Y 0) : Function.Injective (a.conj k) := by
  intro x y e
  have h := congrArg Subtype.val e
  change C.mul (C.mul a.inv x.val) a.hom = C.mul (C.mul a.inv y.val) a.hom at h
  have z := congrArg (fun p => C.mul (C.mul a.hom p) a.inv) h
  apply Subtype.ext
  simp only [C.assoc,a.left,C.mul_one] at z
  simpa only [← C.assoc,a.left,C.one_mul] using z

theorem finite_iff (a : C.Iso X Y 0) : C.FiniteEnd k X ↔ C.FiniteEnd k Y := by
  unfold FiniteEnd
  constructor
  · intro h
    let b : C.Iso Y X 0 :=
      ⟨a.inv,a.hom,by simpa using a.cog,by simpa using a.grade,a.right,a.left⟩
    exact FiniteDimensional.of_injective (b.conj k) (b.conj_injective k)
  · intro h
    exact FiniteDimensional.of_injective (a.conj k) (a.conj_injective k)

end Iso
end Cat

namespace Cat.Functor
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  (F : Functor C D f) {X Y Z T : O}
variable {k : Type u} [Field k] [Enriched k C] [Enriched k D]

def onSpace (h : F.KLinear k) (X Y : O) (i : ℤ) :
    C.space k X Y i →ₗ[k] D.space k (f X) (f Y) i where
  toFun a := ⟨F.map a.val,F.grade (show a.val ∈ C.W X Y i from a.property)⟩
  map_add' a b := Subtype.ext (map_add F.map a.val b.val)
  map_smul' r a := Subtype.ext (h r a.val)

variable {F}

def FullyFaithful.linearEquiv (ff : F.FullyFaithful) (h : F.KLinear k) (X Y : O) (i : ℤ) :
    C.space k X Y i ≃ₗ[k] D.space k (f X) (f Y) i :=
  LinearEquiv.ofBijective (F.onSpace h X Y i) (ff X Y i)

theorem FullyFaithful.finite_iff (ff : F.FullyFaithful) (h : F.KLinear k) (X : O) :
    C.FiniteEnd k X ↔ D.FiniteEnd k (f X) := by
  let a := ff.linearEquiv h X X 0
  unfold FiniteEnd
  constructor
  · intro t
    exact FiniteDimensional.of_injective a.symm.toLinearMap a.symm.injective
  · intro t
    exact FiniteDimensional.of_injective a.toLinearMap a.injective

end Cat.Functor

end HigherReconstruction.Periodic
