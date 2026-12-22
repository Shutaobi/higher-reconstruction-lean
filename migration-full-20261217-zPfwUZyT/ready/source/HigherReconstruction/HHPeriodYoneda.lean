import HigherReconstruction.HHPeriodToThick

/-!
# From a single enhanced action to the scalar comparison

The only comparison hypothesis is the isomorphism on nonpositive
cohomology of the actual map on the generator's dg endomorphisms.
No equivalence with thick(M) or isomorphism of H* of perfect categories
is assumed.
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

namespace DG

def endFree (A : DG k C) (gen : C.Generator Q) : Free (A.endDG Q) C Q where
  gen := gen
  cohom i := (A.cohom Q Q i).toAddEquiv
  one := A.end_one Q
  mul x y e := A.end_mul Q x y e

def endThick (L : DG k D) (M : U) :
    Free (L.endDG M) (D.full (D.thickOf M)) ⟨M,D.thickOf_self M⟩ where
  gen := D.thickOf_generator M
  cohom i := (L.cohom M M i).toAddEquiv
  one := L.end_one M
  mul x y e := L.end_mul M x y e

namespace Strict
variable (a : Strict A L F)

def booth (h : ∀ i : ℤ, i ≤ 0 → Function.Bijective (a.actual.onH Q Q i)) :
    Booth (A.endDG Q) (L.endDG (f Q)) where
  xi := a.endMap Q
  comparison i hi := by
    have e : (a.endMap Q).onH i = a.actual.onH Q Q i := LinearMap.ext (a.endMap_H Q i)
    rw [e]
    exact h i hi

def scalars (gen : C.Generator Q) :
    Scalars (A:=A.endDG Q) (L:=L.endDG (f Q)) (a.endMap Q) Q (F.cod (F.lands gen)) where
  src := A.endFree gen
  tgt := L.endThick (f Q)
  square i x := by
    apply Subtype.ext
    change F.map (A.cohom Q Q i x).val = (L.cohom (f Q) (f Q) i ((a.endMap Q).onH i x)).val
    rw [a.endMap_H,a.square]

theorem recovers (gen : C.Generator Q)
    (h : ∀ i : ℤ, i ≤ 0 → Function.Bijective (a.actual.onH Q Q i))
    (period : PeriodUnit (L.endDG (f Q)) (-2)) : (F.cod (F.lands gen)).Tail Q :=
  (a.booth h).tail (a.scalars gen) period

end Strict
end DG
end Cat

end HigherReconstruction.Periodic
