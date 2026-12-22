import HigherReconstruction.DiagonalBRTVNativeBoundedZeroMul31

/-!
The prequotient dg table of all bounded coherent complexes, expressed
in the actual word-length-zero carriers to keep the universe of the
named inclusion fixed. Multiplication and differential were read as
the original bounded composition and signed commutator. Inheritance
uses the actual length-zero injection rather than any quasi-inverse.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh PointRecovery.Morita DiagonalWeights
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)
local notation "W" => nativeWordTable31 k K

theorem nativeZeroIn_d31 {A B : BoundedCoh R} (q : ℤ)
    (x : (block k K A 0 B q : Type (u+1))) :
    wordIn k K 0 (q+1) ((wordZeroCochain31 k K A B).d q x) =
      ((W).hom A B).d q (wordIn k K 0 q x) :=
  ((wordZeroChain31 k K A B).comm q x).symm

def nativeBoundedZeroTable31 : Table.{u,u+1,u+1} k (BoundedCoh R) where
  hom := wordZeroCochain31 k K
  id A := ULift.up (idHom A)
  m e := nativeZeroMul31 k K e
  closed A := (wordZeroBlockCycle31 k K 0 (idHom A) (idHom_closed A)).property
  unit := by
    intro A B p x
    constructor
    · apply nativeZeroIn_injective31 k K (A:=A) (B:=B) p
      rw [nativeZeroMul_in31]
      exact ((W).unit (wordIn k K 0 p x)).1
    · apply nativeZeroIn_injective31 k K (A:=A) (B:=B) p
      rw [nativeZeroMul_in31]
      exact ((W).unit (wordIn k K 0 p x)).2
  assoc := by
    intro A B C D p q r n t e h x y z
    apply nativeZeroIn_injective31 k K (A:=A) (B:=D) t
    simp only [nativeZeroMul_in31]
    exact (W).assoc e h (wordIn k K 0 p x) (wordIn k K 0 q y) (wordIn k K 0 r z)
  leibniz := by
    intro A B C p q n e x y
    apply nativeZeroIn_injective31 k K (A:=A) (B:=C) (n+1)
    simp only [map_add,nativeZeroIn_d31,nativeZeroMul_in31,twist_map]
    exact (W).leibniz e (wordIn k K 0 p x) (wordIn k K 0 q y)

#print axioms nativeZeroIn_d31
#print axioms nativeBoundedZeroTable31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
