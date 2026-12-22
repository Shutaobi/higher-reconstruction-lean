import HigherReconstruction.DiagonalBRTVCWOmegaActualWordTargetGen31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalH31
import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31
import HigherReconstruction.DiagonalBRTVNativeWordHZeroFunctor31

/-! Apply the verified word evaluator on the actual full singular
Yoneda table, using its actual Θ and actual perfect-object ε. No
ULift replacement of the smaller Hom table is used. CW73 is visible
as an input, and neither quasi-isomorphism nor Hochschild lift is
asserted here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita
open BoundedCoh BoundedQuotient
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (hCW : CW73FirstDerivedHomInvariant31 k R)
local notation "K" => nativePerfectK31 R
local notation "SY" => actualSYTable31 k (R:=R)
local notation "G" => actualSYWordTargetGen31 k hCW
local notation "hd" => actualSYWordTarget_zeroComm31 k hCW
local notation "hi" => actualSYWordTarget_id31 k hCW
local notation "hm" => actualSYWordTarget_zeroMul31 k hCW
local notation "he" => actualSYWordTarget_epsDiff31 k hCW

def actualSYWordEval31 (A B : BoundedCoh R) (p : ℤ) :
    Word k K A B p →ₗ[k] ((SY).hom A B).X p :=
  wordTargetEval31 k K G A B p

theorem actualSYWordEval_d31 {A B : BoundedCoh R} (p : ℤ) (x : Word k K A B p) :
    ((SY).hom A B).d p (actualSYWordEval31 k hCW A B p x) =
      actualSYWordEval31 k hCW A B (p+1) (wordD31 k K p x) :=
  wordTargetEval_d31 k K G hd hi hm he p x

theorem actualSYWordEval_mul31 {A B C : BoundedCoh R} {p q n : ℤ} (e : p+q=n)
    (y : Word k K B C p) (x : Word k K A B q) :
    actualSYWordEval31 k hCW A C n (nativeWordTableM31 k K e y x) =
      (SY).m e (actualSYWordEval31 k hCW B C p y) (actualSYWordEval31 k hCW A B q x) :=
  wordTargetEval_m31 k K G hm hi e y x

theorem actualSYWordEval_zero31 {A B : BoundedCoh R} (p : ℤ) (f : Homogeneous A B p) :
    actualSYWordEval31 k hCW A B p (zeroWord k K f) =
      actualSYThetaOnZero31 k K A B p (ULift.up f) :=
  wordTargetEval31_zeroWord k K G A B p f

theorem actualSYWordEval_epsilon31 (A : BoundedCoh R) (hA : K A) :
    actualSYWordEval31 k hCW A A (-1) (epsilonWord31 k K A hA) =
      actualSYNativePerfectEpsilon31 k hCW A hA :=
  wordTargetEval_epsilon_actual31 k K G A hA hi

def actualSYWordHZeroFunctor31 :
    WordHZeroObj31 k K ⥤ Table.OriginalHZeroObj31 SY :=
  nativeWordStandardHZeroFunctor31 k K ⋙ wordTargetHZeroFunctor31 k K G hd hi hm he

def actualSYWordThetaCycle31 {A B : BoundedCoh R} (f : A ⟶ B) : (SY).ZMap A B 0 :=
  wordTargetCycles31 k K G hd hi hm he A B 0
    (wordZeroCycle31 k K (ofChain (A:=A) (B:=B) f).val (ofChain (A:=A) (B:=B) f).property)

theorem actualSYWordThetaCycle_val31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (actualSYWordThetaCycle31 k hCW f).val =
      actualSYThetaOnZero31 k K A B 0 (ULift.up (ofChain (A:=A) (B:=B) f).val) :=
  actualSYWordEval_zero31 k hCW 0 (ofChain (A:=A) (B:=B) f).val

theorem actualSYWordHZeroFunctor_raw31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (actualSYWordHZeroFunctor31 k hCW).map ((wordHZeroChainFunctor31 k K).map f) =
      Table.degreeZero (actualSYWordThetaCycle31 k hCW f) := by
  let x := wordZeroCycle31 k K (ofChain (A:=A) (B:=B) f).val (ofChain (A:=A) (B:=B) f).property
  change wordTargetH31 k K G hd hi hm he A B 0
      (nativeWordStandardHZeroEquiv31 k K A B (wordHZeroClass31 k K A B x)) = _
  rw [nativeWordStandardHZeroEquiv31_class]
  exact wordTargetH_cls31 k K G hd hi hm he A B 0 x

#print axioms actualSYWordEval_d31
#print axioms actualSYWordEval_mul31
#print axioms actualSYWordEval_zero31
#print axioms actualSYWordEval_epsilon31
#print axioms actualSYWordHZeroFunctor_raw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
