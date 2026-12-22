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
open DiagonalTower (Cochain)
open DiagonalClasses (cycles)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)
local notation "W" => nativeWordTable31 k K

/-- The existing native length-zero Hom operations, using the same
block carrier and actual internal differential. -/
def nativeBoundedZeroCochain31 (A B : BoundedCoh R) : Cochain.{u,u+1} k where
  X q := (block k K A 0 B q : Type (u+1))
  d := internalN k K A 0 B
  dd q x := LinearMap.congr_fun (internalN_square k K A 0 B q) x

def nativeBoundedZeroCycle31 {A B : BoundedCoh R}
    (q : ℤ) (f : Homogeneous A B q) (hf : delta q f = 0) :
    cycles (nativeBoundedZeroCochain31 k K A B) q :=
  ⟨ULift.up f, by
    change (ULift.up (delta q f) : (block k K A 0 B (q+1) : Type (u+1))) = 0
    exact congrArg (fun g : Homogeneous A B (q+1) =>
      (ULift.up g : (block k K A 0 B (q+1) : Type (u+1)))) hf⟩

theorem nativeZeroIn_d31 {A B : BoundedCoh R} (q : ℤ)
    (x : (block k K A 0 B q : Type (u+1))) :
    wordIn k K 0 (q+1) ((nativeBoundedZeroCochain31 k K A B).d q x) =
      ((W).hom A B).d q (wordIn k K 0 q x) :=
  (wordD31_wordIn_zero k K q x).symm

def nativeBoundedZeroTable31 : Table.{u,u+1,u+1} k (BoundedCoh R) where
  hom := nativeBoundedZeroCochain31 k K
  id A := ULift.up (idHom A)
  m e := nativeZeroMul31 k K e
  closed A := (nativeBoundedZeroCycle31 k K 0 (idHom A) (idHom_closed A)).property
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
