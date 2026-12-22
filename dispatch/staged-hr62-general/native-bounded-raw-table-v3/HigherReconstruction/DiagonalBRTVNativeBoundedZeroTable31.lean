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
    let wx : Word k K A B p := wordIn k K 0 p x
    let iA : (block k K A 0 A 0 : Type (u+1)) := ULift.up (idHom A)
    let iB : (block k K B 0 B 0 : Type (u+1)) := ULift.up (idHom B)
    constructor
    · apply nativeZeroIn_injective31 k K (A:=A) (B:=B) p
      exact (nativeZeroMul_in31 k K (A:=A) (B:=B) (C:=B) (zero_add p) iB x).trans
        ((W).unit wx).1
    · apply nativeZeroIn_injective31 k K (A:=A) (B:=B) p
      exact (nativeZeroMul_in31 k K (A:=A) (B:=A) (C:=B) (add_zero p) x iA).trans
        ((W).unit wx).2
  assoc := by
    intro A B C D p q r n t e h x y z
    let wx : Word k K C D p := wordIn k K 0 p x
    let wy : Word k K B C q := wordIn k K 0 q y
    let wz : Word k K A B r := wordIn k K 0 r z
    let e' : p+(q+r)=t := by omega
    let a := nativeZeroMul31 k K (A:=B) (B:=C) (C:=D) e x y
    let b := nativeZeroMul31 k K (A:=A) (B:=B) (C:=C) (rfl : q+r=q+r) y z
    have hl := (nativeZeroMul_in31 k K (A:=A) (B:=B) (C:=D) h a z).trans
      (congrArg (fun u : Word k K B D n => (W).m h u wz)
        (nativeZeroMul_in31 k K (A:=B) (B:=C) (C:=D) e x y))
    have hr := (nativeZeroMul_in31 k K (A:=A) (B:=C) (C:=D) e' x b).trans
      (congrArg (fun u : Word k K A C (q+r) => (W).m e' wx u)
        (nativeZeroMul_in31 k K (A:=A) (B:=B) (C:=C) (rfl : q+r=q+r) y z))
    apply nativeZeroIn_injective31 k K (A:=A) (B:=D) t
    exact hl.trans (((W).assoc e h wx wy wz).trans hr.symm)
  leibniz := by
    intro A B C p q n e x y
    let wx : Word k K B C p := wordIn k K 0 p x
    let wy : Word k K A B q := wordIn k K 0 q y
    let a := nativeZeroMul31 k K (A:=A) (B:=B) (C:=C) e x y
    let el : p+1+q=n+1 := by omega
    let er : p+(q+1)=n+1 := by omega
    let dx := (nativeBoundedZeroCochain31 k K B C).d p x
    let dy := (nativeBoundedZeroCochain31 k K A B).d q y
    have hl := (nativeZeroIn_d31 k K (A:=A) (B:=C) n a).trans
      (congrArg (fun u : Word k K A C n => ((W).hom A C).d n u)
        (nativeZeroMul_in31 k K (A:=A) (B:=B) (C:=C) e x y))
    have h₁ := (nativeZeroMul_in31 k K (A:=A) (B:=B) (C:=C) el dx y).trans
      (congrArg (fun u : Word k K B C (p+1) => (W).m el u wy)
        (nativeZeroIn_d31 k K (A:=B) (B:=C) p x))
    have h₂ := (nativeZeroMul_in31 k K (A:=A) (B:=B) (C:=C) er x dy).trans
      (congrArg (fun u : Word k K A B (q+1) => (W).m er wx u)
        (nativeZeroIn_d31 k K (A:=A) (B:=B) q y))
    apply nativeZeroIn_injective31 k K (A:=A) (B:=C) (n+1)
    rw [map_add,twist_map]
    exact hl.trans (((W).leibniz e wx wy).trans
      (congrArg₂ HAdd.hAdd h₁.symm (congrArg (twist p) h₂.symm)))

#print axioms nativeZeroIn_d31
#print axioms nativeBoundedZeroTable31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
