import HigherReconstruction.HHPeriodEnd
import HigherReconstruction.HHPeriodOwnGenerator

/-!
# Landing the extension functor in the correct full dg subcategory

Codomain restriction leaves every chain-level map unchanged. For the
endomorphism algebra of Q it is an honest unital dg map, including the
correct order of the two factors.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
open HHPrimitive.COS HHBarMap.DGSide
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  {F : Functor C D f} {Q : O}
variable {k : Type u} [Field k] [Enriched k C] [Enriched k D]
  {A : DG k C} {L : DG k D}

namespace Functor
variable (F : Functor C D f)

include F in
theorem lands (h : C.Generator Q) (X : O) : D.thickOf (f Q) (f X) :=
  h _ (F.preimage (D.thickOf_thick (f Q))) (D.thickOf_self (f Q)) X

def codObj {P : U → Prop} (f : O → U) (h : ∀ X, P (f X)) (X : O) : Subtype P :=
  ⟨f X,h X⟩

def cod {P : U → Prop} (h : ∀ X, P (f X)) : Functor C (D.full P) (codObj f h) where
  map := F.map
  grade a := F.grade a
  one X := F.one X
  mul a b := F.mul a b
  tri t := D.full_triangle (F.tri t)

end Functor

namespace DG.Strict
variable (a : Strict A L F)

def toThick (h : C.Generator Q) :
    Strict A (L.full (D.thickOf (f Q))) (F.cod (F.lands h)) where
  actual := {
    raw := a.actual.raw.cod (F.lands h)
    linear r x := a.actual.linear r x
    chain x := a.actual.chain x }
  square X Y i x := a.square X Y i x

def endMap (X : O) : StrictDG (A.endDG X).W (A.endDG X).d (L.endDG (f X)).W (L.endDG (f X)).d where
  alg := {
    toFun := a.actual.raw.map
    map_add' := fun x y => map_add _ x y
    map_zero' := map_zero _
    map_one' := a.actual.raw.one X
    map_mul' := fun x y => a.actual.raw.mul y x
    commutes' := by
      intro r
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
      change a.actual.raw.map (r • A.chain.raw.one X) = r • L.chain.raw.one (f X)
      rw [a.actual.linear,a.actual.raw.one] }
  grade h := a.actual.raw.grade h
  chain x := a.actual.chain x

theorem endMap_H (X : O) (i : ℤ) (x : A.chain.H X X i) :
    (a.endMap X).onH i x = a.actual.onH X X i x := by
  obtain ⟨w,rfl⟩ := (At.boundaries (A.chain.raw.space k X X) (A.chain.d X X) i).mkQ_surjective x
  rfl

end DG.Strict
end Cat

end HigherReconstruction.Periodic
