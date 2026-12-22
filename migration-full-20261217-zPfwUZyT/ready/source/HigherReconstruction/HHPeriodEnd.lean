import HigherReconstruction.HHPeriodDGPair

/-!
# The honest endomorphism dg algebra of an object

The carrier is the Hom complex in the given enhancement. Thus its
multiplication x*y is first y, then x, and we do not posit a linear
identification with an unrelated periodic algebra.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
open HigherReconstruction.HHPrimitive.COS
variable {k : Type u} [Field k] {O U : Type v} {C : Cat.{u} O} [Enriched k C]

def endRing (C : Cat.{u} O) (X : O) : Ring (C.Hom X X) where
  __ := C.add X X
  one := C.one X
  mul a b := C.mul b a
  mul_one a := C.one_mul a
  one_mul a := C.mul_one a
  mul_assoc a b c := (C.assoc c b a).symm
  zero_mul a := C.mul_zero a
  mul_zero a := C.zero_mul a
  left_distrib a b c := C.add_mul b c a
  right_distrib a b c := C.mul_add c a b

def endAlgebra (k : Type u) [Field k] (C : Cat.{u} O) [Enriched k C] (X : O) :
    letI := C.endRing X
    Algebra k (C.Hom X X) :=
  letI := C.endRing X
  Algebra.ofModule (fun r a b => Enriched.smul_right r b a)
    (fun r a b => Enriched.smul_left r b a)

namespace DG
variable (B : DG k C) (X : O)

def endDG : AlgebraDG k :=
  letI := B.chain.raw.endRing X
  letI := B.chain.raw.endAlgebra k X
  { T := B.chain.raw.Hom X X
    W := B.chain.raw.space k X X
    d := B.chain.d X X
    valid := {
      grading := B.chain.internal X X
      unit := B.chain.raw.one_mem X
      product := fun h t => B.chain.raw.mul_mem' t h (add_comm _ _)
      shift := fun h => B.chain.shift h
      square := fun x => B.chain.zero x
      leibniz := fun h y => B.chain.leibniz y _ h } }

theorem end_one :
    (B.cohom X X 0 (cls (B.endDG X) 0 (unitCy (B.endDG X)))).val = C.one X :=
  B.one X

theorem end_mul {i j l : ℤ} (a : Cy (B.endDG X) i) (b : Cy (B.endDG X) j) (e : j+i=l) :
    C.mul (B.cohom X X i (cls (B.endDG X) i a)).val
      (B.cohom X X j (cls (B.endDG X) j b)).val =
      (B.cohom X X l (cls (B.endDG X) l (product b a e))).val := by
  have h : l = i+j := by omega
  revert e
  rw [h]
  intro e
  exact (B.mul (X:=X) (Y:=X) (Z:=X) (i:=i) (j:=j) a b).symm

end DG
end Cat

end HigherReconstruction.Periodic
