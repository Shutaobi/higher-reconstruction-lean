import HigherReconstruction.DiagonalBRTVNativeStalkZeroShiftIso31
import HigherReconstruction.DiagonalBRTVLiteralCokerAlternatingConnectingStep31

/-! Iterate the same actual qAc connecting maps in order. The signed index
r is the exact integer 0, r+1 recursion, so the transition targets agree
definitionally. Identify its endpoint with the numerical Nat shift only
once, by the indicated equality of integers. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

def actualLiteralConnectingParityAt31 (initial : Bool) : ℕ → Bool
  | 0 => initial
  | n+1 => Bool.not (actualLiteralConnectingParityAt31 initial n)

def actualLiteralConnectingShiftIndex31 : ℕ → ℤ
  | 0 => 0
  | n+1 => actualLiteralConnectingShiftIndex31 n + 1

theorem actualLiteralConnectingShiftIndex_nat31 (n : ℕ) :
    actualLiteralConnectingShiftIndex31 n = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      calc
        _ = (n : ℤ) + 1 := congrArg (fun z : ℤ => z+1) ih
        _ = (n.succ : ℤ) := by omega

abbrev actualLiteralConnectingCokerAt31 (initial : Bool) (n : ℕ) : Coh R :=
  actualLiteralConnectingParityCoker31 s Q (actualLiteralConnectingParityAt31 initial n)

abbrev actualLiteralConnectingLevel31 (initial : Bool) (n : ℕ) : FirstDerived R :=
  (qAc R).obj (nativeShift31 (object (actualLiteralConnectingCokerAt31 s Q initial n))
    (actualLiteralConnectingShiftIndex31 n))

def actualLiteralCokerConnectingIterate31 [Fintype I] (a : Affine F)
    (initial : Bool) (n : ℕ) :
    (qAc R).obj (object (actualLiteralConnectingParityCoker31 s Q initial)) ⟶
      actualLiteralConnectingLevel31 s Q initial n :=
  Nat.rec (motive := fun m =>
      (qAc R).obj (object (actualLiteralConnectingParityCoker31 s Q initial)) ⟶
        actualLiteralConnectingLevel31 s Q initial m)
    (((qAc R).mapIso
      (actualNativeStalkZeroShiftIso31 (actualLiteralConnectingParityCoker31 s Q initial))).hom)
    (fun m prev => prev ≫ actualLiteralConnectingParityStep31 s Q a
      (actualLiteralConnectingParityAt31 initial m) (actualLiteralConnectingShiftIndex31 m))
    n

theorem actualLiteralCokerConnectingIterate_zero31 [Fintype I] (a : Affine F) (initial : Bool) :
    actualLiteralCokerConnectingIterate31 s Q a initial 0 =
      ((qAc R).mapIso
        (actualNativeStalkZeroShiftIso31 (actualLiteralConnectingParityCoker31 s Q initial))).hom :=
  rfl

theorem actualLiteralCokerConnectingIterate_succ31 [Fintype I] (a : Affine F)
    (initial : Bool) (n : ℕ) :
    actualLiteralCokerConnectingIterate31 s Q a initial n.succ =
      actualLiteralCokerConnectingIterate31 s Q a initial n ≫
        actualLiteralConnectingParityStep31 s Q a
          (actualLiteralConnectingParityAt31 initial n) (actualLiteralConnectingShiftIndex31 n) :=
  rfl

def actualLiteralConnectingLevelNatIso31 (initial : Bool) (n : ℕ) :
    actualLiteralConnectingLevel31 s Q initial n ≅
      (qAc R).obj (nativeShift31 (object (actualLiteralConnectingCokerAt31 s Q initial n)) (n : ℤ)) :=
  eqToIso (congrArg
    (fun r : ℤ => (qAc R).obj (nativeShift31
      (object (actualLiteralConnectingCokerAt31 s Q initial n)) r))
    (actualLiteralConnectingShiftIndex_nat31 n))

def actualLiteralCokerConnectingIterateNat31 [Fintype I] (a : Affine F)
    (initial : Bool) (n : ℕ) :
    (qAc R).obj (object (actualLiteralConnectingParityCoker31 s Q initial)) ⟶
      (qAc R).obj (nativeShift31 (object (actualLiteralConnectingCokerAt31 s Q initial n)) (n : ℤ)) :=
  actualLiteralCokerConnectingIterate31 s Q a initial n ≫
    (actualLiteralConnectingLevelNatIso31 s Q initial n).hom

#print axioms actualLiteralConnectingShiftIndex_nat31
#print axioms actualLiteralCokerConnectingIterate31
#print axioms actualLiteralCokerConnectingIterate_zero31
#print axioms actualLiteralCokerConnectingIterate_succ31
#print axioms actualLiteralCokerConnectingIterateNat31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
