import HigherReconstruction.DiagonalBRTVNativeStalkLinearEquivIso31
import HigherReconstruction.DiagonalBRTVLiteralSuspendCokerR31
import HigherReconstruction.DiagonalBRTVLiteralCokerIteratedConnectingQPerfIso31

/-! Remove a nonnegative shift of the actual entry cokernel of the same
literal factorization. The previously fixed signed path is traversed
from the parity that really ends at the entry cokernel. The normalized
starting object is the entry of Q or of its original signed suspension. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

def actualNativeLiteralPositiveCosyzygyFactor31 : Bool → Z2.Factor (P k I) F
  | false => Q
  | true => Z2.Factor.literalSuspendFactor31 Q

private theorem nativeLiteralCosyzygyParity_not31 (b : Bool) (n : ℕ) :
    actualLiteralConnectingParityAt31 (Bool.not b) n =
      Bool.not (actualLiteralConnectingParityAt31 b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool.not (actualLiteralConnectingParityAt31 (Bool.not b) n) =
      Bool.not (Bool.not (actualLiteralConnectingParityAt31 b n))
    rw [ih]

private theorem nativeLiteralCosyzygyParity_invol31 (b : Bool) (n : ℕ) :
    actualLiteralConnectingParityAt31 (actualLiteralConnectingParityAt31 b n) n = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool.not (actualLiteralConnectingParityAt31
      (Bool.not (actualLiteralConnectingParityAt31 b n)) n) = b
    rw [nativeLiteralCosyzygyParity_not31, ih, Bool.not_not]

def actualNativeLiteralPositiveCosyzygyRead31 (b : Bool) :
    (s.entryCok (actualNativeLiteralPositiveCosyzygyFactor31 Q b)).M ≃ₗ[R]
      (actualLiteralConnectingParityCoker31 s Q b).M := by
  cases b
  · exact LinearEquiv.refl R _
  · exact literalSuspendCokerR31 s Q

def actualNativeLiteralPositiveCosyzygyIso31 [Fintype I] (a : Affine F) (n : ℕ) :
    (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object (s.entryCok Q)) (n : ℤ))) ≅
      (qPerf31 R).obj ((qAc R).obj (object
        (s.entryCok (actualNativeLiteralPositiveCosyzygyFactor31 Q
          (actualLiteralConnectingParityAt31 false n))))) := by
  let b := actualLiteralConnectingParityAt31 false n
  let G : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let e₀ := actualNativeStalkLinearEquivIso31
    (M:=s.entryCok (actualNativeLiteralPositiveCosyzygyFactor31 Q b))
    (N:=actualLiteralConnectingParityCoker31 s Q b)
    (actualNativeLiteralPositiveCosyzygyRead31 s Q b)
  let H : Bool → SecondDerived31 R :=
    fun j => G.obj (nativeShift31 (object (actualLiteralConnectingParityCoker31 s Q j)) (n : ℤ))
  have hb : actualLiteralConnectingParityAt31 b n = false :=
    nativeLiteralCosyzygyParity_invol31 false n
  let e₁ : H (actualLiteralConnectingParityAt31 b n) ≅ H false := eqToIso (congrArg H hb)
  exact (G.mapIso e₀ ≪≫ actualLiteralCokerConnectingIterateNatQPerfIso31 s Q a b n ≪≫ e₁).symm

#print axioms actualNativeLiteralPositiveCosyzygyFactor31
#print axioms actualNativeLiteralPositiveCosyzygyRead31
#print axioms actualNativeLiteralPositiveCosyzygyIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
