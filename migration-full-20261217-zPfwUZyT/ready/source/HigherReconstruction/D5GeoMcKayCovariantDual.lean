import HigherReconstruction.D5GeoCechDualColumns
import HigherReconstruction.D5GeoLocalize

/-! Actual invariant evaluation and extension from two principal opens.
Local perfectness is the comparison on the free-action torsor, not an
assumption of the global covariant dual equivalence. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.McKayCovariant
open Module
universe u
variable {R S W G : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup W] [Module S W] [Module R W] [IsScalarTower R S W]

variable (a : G → S ≃ₐ[R] S) (u : G → W →ₗ[R] W)

def scalarFixed : Submodule R S where
  carrier := {x | ∀ g, a g x = x}
  zero_mem' := fun g => map_zero (a g)
  add_mem' x y := fun g => by simp [x g,y g]
  smul_mem' r x hx g := by simp [hx g]

def covariant : Submodule R W where
  carrier := {x | ∀ g, u g x = x}
  zero_mem' := fun g => map_zero (u g)
  add_mem' x y := fun g => by simp [x g,y g]
  smul_mem' r x hx g := by simp [hx g]

def contravariant : Submodule R (W →ₗ[S] S) where
  carrier := {f | ∀ g x, f (u g x) = a g (f x)}
  zero_mem' := by intro g x; change (0:S) = a g 0; rw [map_zero]
  add_mem' f h := by intro g x; change _ + _ = a g (_ + _); rw [map_add,f g x,h g x]
  smul_mem' r f hf g x := by
    change r • f (u g x) = a g (r • f x)
    rw [hf g x,map_smul]

def scalarInto : R →ₗ[R] scalarFixed a :=
  (Algebra.linearMap R S).codRestrict _ (fun r g => (a g).commutes r)

def scalarBack (hi : Function.Injective (algebraMap R S))
    (hs : ∀ x : scalarFixed a, ∃ r, algebraMap R S r = x.val) :
    scalarFixed a ≃ₗ[R] R :=
  (LinearEquiv.ofBijective (scalarInto a) ⟨fun _ _ e => hi (congrArg Subtype.val e),
    fun x => (hs x).elim fun r h => ⟨r,Subtype.ext h⟩⟩).symm

variable (back : scalarFixed a →ₗ[R] R)

def evaluate : contravariant a u →ₗ[R] Module.Dual R (covariant u) where
  toFun f :=
    { toFun := fun x => back ⟨f.val x.val, fun g =>
        ((f.property g x.val).symm.trans (congrArg f.val (x.property g)))⟩
      map_add' := by
        intro x y
        rw [←map_add]
        apply congrArg back
        exact Subtype.ext (map_add f.val x.val y.val)
      map_smul' := by
        intro r x
        change back _ = r • back _
        rw [←map_smul]
        apply congrArg back
        exact Subtype.ext ((f.val.restrictScalars R).map_smul r x.val) }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro x
    change back _ = back _ + back _
    rw [←map_add]
    rfl
  map_smul' := by
    intro r f
    apply LinearMap.ext
    intro x
    change back _ = r • back _
    rw [←map_smul]
    rfl

theorem evaluate_at (f : contravariant a u) (x : covariant u) :
    (evaluate a u back f) x =
      back ⟨f.val x.val, fun g => (f.property g x.val).symm.trans (congrArg f.val (x.property g))⟩ :=
  rfl

open HigherReconstruction.D5Contact.Formal.Geometry

/-- The literal pairing is the global isomorphism; no arbitrary replacement
of the covariant modules or a whole-model equivalence is needed. -/
def extendEvaluation
    [IsReflexive R (contravariant a u)] {x y : R} (regular : RegularPair x y)
    (ha : Function.Bijective (RegularPair.localized (P:=contravariant a u) (T:=Module.Dual R (covariant u)) x (evaluate a u back)))
    (hb : Function.Surjective (RegularPair.localized (P:=contravariant a u) (T:=Module.Dual R (covariant u)) y (evaluate a u back))) :
    (contravariant a u) ≃ₗ[R] Module.Dual R (covariant u) :=
  LinearEquiv.ofBijective (evaluate a u back)
    (regular.extend ha hb (fun n f g eq => by
      apply LinearMap.ext
      intro z
      have e := DFunLike.congr_fun eq z
      change x^n * f z = x^n * g z at e
      exact regular.power_cancel n e))

section Character
variable {W' : Type u} [AddCommGroup W'] [Module R W']
  (u' : G → W' →ₗ[R] W') (dual : W' ≃ₗ[R] (W →ₗ[S] S))

/-- A generator-compatible identification of the dual representation on
the covering space restricts to the literal contragredient invariants.
Surjectivity is supplied by the inverse group action. -/
def fixedDualCharacter
    (onto : ∀ g, Function.Surjective (u g))
    (twist : ∀ g w v, dual (u' g w) (u g v) = a g (dual w v)) :
    covariant u' ≃ₗ[R] contravariant a u := by
  have equiv (w : W') : w ∈ covariant u' ↔ dual w ∈ contravariant a u := by
    constructor
    · intro hw g v
      exact (congrArg (fun x => dual x (u g v)) (hw g)).symm.trans (twist g w v)
    · intro hw g
      apply dual.injective
      apply LinearMap.ext
      intro v
      obtain ⟨y,rfl⟩ := onto g v
      exact (twist g w y).trans (hw g y).symm
  let f : covariant u' →ₗ[R] contravariant a u :=
    (dual.toLinearMap.comp (covariant u').subtype).codRestrict _ (fun x => (equiv x.val).mp x.property)
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (dual.injective (congrArg Subtype.val h))
  · intro x
    obtain ⟨w,hw⟩ := dual.surjective x.val
    refine ⟨⟨w,(equiv w).mpr (hw.symm ▸ x.property)⟩,Subtype.ext hw⟩

#print axioms fixedDualCharacter
end Character

#print axioms evaluate_at
#print axioms extendEvaluation
end HigherReconstruction.D5Contact.Formal.Geometry.McKayCovariant
