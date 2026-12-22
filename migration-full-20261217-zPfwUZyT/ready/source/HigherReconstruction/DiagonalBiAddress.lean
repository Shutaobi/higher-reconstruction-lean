import HigherReconstruction.DiagonalOrdinaryFrame

/-!
# The tensor indices are exactly the two-period matrix tests

The inverse records the exponents of the two independent copies of u
as outer-minus-inner and inner. This would fail for a relative tensor.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalTensor Side

abbrev Bi (I : Type*) [Fintype I] := DiagonalTensor.Pair (Address I first) (Address I second)
abbrev Location (I : Type*) [Fintype I] := Leg I × Leg I × ℤ × ℤ

namespace Bi
variable {n : ℤ}

def loc (j : Bi I n) : Location I := (j.a.i,j.c.i,j.a.q + j.c.q,j.c.q)

def address (i j : Leg I) (q r : ℤ) (hq : 2*q=n+shift first i+shift second j) : Bi I n where
  atPos := ⟨2*(q-r)-shift first i,2*r-shift second j,by omega⟩
  a := ⟨i,q-r,by simp⟩
  c := ⟨j,r,by simp⟩

theorem loc_address (i j : Leg I) (q r : ℤ) (hq : 2*q=n+shift first i+shift second j) :
    loc (address i j q r hq) = (i,j,q,r) := by
  change (i,j,q-r+r,r) = _
  rw [sub_add_cancel]

theorem loc_inj : Function.Injective (loc (I := I) (n := n)) := by
  rintro ⟨⟨p,q,e⟩,⟨i,r,hi⟩,⟨j,s,hj⟩⟩ ⟨⟨p',q',e'⟩,⟨i',r',hi'⟩,⟨j',s',hj'⟩⟩ h
  change (i,j,r+s,s) = (i',j',r'+s',s') at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,H,rfl⟩ := h
  change 2*r=p+shift first i at hi
  change 2*r'=p'+shift first i at hi'
  change 2*s=q+shift second j at hj
  change 2*s=q'+shift second j at hj'
  obtain rfl : r=r' := by omega
  obtain rfl : p=p' := by omega
  obtain rfl : q=q' := by omega
  rfl

def sign (j : Bi I n) : ℤ := if j.atPos.q%2=0 then 0 else
  -(len I j.a.i - len I j.c.i)

theorem signs_cancel (j : Bi I n) (x : k) : twist (sign j) (twist (sign j) x) = x := by
  unfold twist
  split <;> simp

#print axioms loc_inj
#print axioms address
end Bi
end
end HigherReconstruction.DiagonalOrdinary
