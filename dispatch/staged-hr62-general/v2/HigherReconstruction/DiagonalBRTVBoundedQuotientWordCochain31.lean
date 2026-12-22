import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31Square
import HigherReconstruction.DiagonalCohomology

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open DiagonalTower (Cochain Chain)
open DiagonalClasses (cycles H cls onCycles onH)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

def wordCochain31 (A B : BoundedCoh R) : Cochain.{u,u+1} k where
  X := Word k K A B
  d := wordD31 k K (A:=A) (B:=B)
  dd q x := LinearMap.congr_fun (wordD31_square k K (A:=A) (B:=B) q) x

def wordZeroCochain31 (A B : BoundedCoh R) : Cochain.{u,u+1} k where
  X q := (block k K A 0 B q : Type (u+1))
  d := internalN k K A 0 B
  dd q x := LinearMap.congr_fun (internalN_square k K A 0 B q) x

def wordZeroChain31 (A B : BoundedCoh R) :
    Chain (wordZeroCochain31 k K A B) (wordCochain31 k K A B) where
  app q := wordIn k K (A:=A) (B:=B) 0 q
  comm q x := wordD31_wordIn_zero k K q x

variable {A B : BoundedCoh R}

def wordZeroBlockCycle31 (q : ℤ) (f : Homogeneous A B q) (hf : delta q f = 0) :
    cycles (wordZeroCochain31 k K A B) q :=
  ⟨ULift.up f, by
    change (ULift.up (delta q f) : (block k K A 0 B (q+1) : Type (u+1))) = 0
    exact congrArg (fun g : Homogeneous A B (q+1) =>
      (ULift.up g : (block k K A 0 B (q+1) : Type (u+1)))) hf⟩

def wordZeroCycle31 (q : ℤ) (f : Homogeneous A B q) (hf : delta q f = 0) :
    cycles (wordCochain31 k K A B) q :=
  onCycles (wordZeroChain31 k K A B) q (wordZeroBlockCycle31 k K q f hf)

theorem wordZeroCycle31_same (q : ℤ) (f : Homogeneous A B q) (hf : delta q f = 0) :
    (wordZeroCycle31 k K q f hf).val = zeroWord k K f := rfl

theorem wordZeroCycle31_readback (q : ℤ) (f : Homogeneous A B q) (hf : delta q f = 0) :
    DirectSum.component k ℕ (fun n => (block k K A n B q : Type (u+1))) 0
        (wordZeroCycle31 k K q f hf).val = ULift.up f :=
  DirectSum.component.lof_self k _ _

def wordZeroClass31 (q : ℤ) (f : Homogeneous A B q) (hf : delta q f = 0) :
    H (wordCochain31 k K A B) q :=
  onH (wordZeroChain31 k K A B) q
    (cls (wordZeroCochain31 k K A B) q (wordZeroBlockCycle31 k K q f hf))

theorem wordZeroClass31_is_literal (q : ℤ) (f : Homogeneous A B q) (hf : delta q f = 0) :
    wordZeroClass31 k K q f hf = cls (wordCochain31 k K A B) q (wordZeroCycle31 k K q f hf) :=
  DiagonalClasses.onH_cls (wordZeroChain31 k K A B) (wordZeroBlockCycle31 k K q f hf)

#print axioms wordCochain31
#print axioms wordZeroChain31
#print axioms wordZeroCycle31_same
#print axioms wordZeroCycle31_readback
#print axioms wordZeroClass31_is_literal
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
