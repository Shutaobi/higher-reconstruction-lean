import HigherReconstruction.DiagonalWalkNativeHochArityGauge31
import HigherReconstruction.DiagonalWalkActualHochschild31

/-! An actual linear parity equivalence on the native full cochain
spaces, preserving original multlinearity and the fixed labels. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
variable {x y : S} {r n : ℤ}
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 153000

def nativeHochRawArityGauge31 (L : Table.{u,max u v,w} k S) (r : ℤ) : RawTerms31 L r →ₗ[k] RawTerms31 L r where
  toFun f x y w :=
    rawTwistLM31 (k:=k) ((L.hom x y).X (w.deg+r)) (r-(nativeHochWalkLength31 w : ℤ)) (f x y w)
  map_add' f g := by
    funext x y w
    exact map_add (rawTwistLM31 (k:=k) ((L.hom x y).X (w.deg+r)) (r-(nativeHochWalkLength31 w : ℤ))) _ _
  map_smul' c f := by
    funext x y w
    exact map_smul (rawTwistLM31 (k:=k) ((L.hom x y).X (w.deg+r)) (r-(nativeHochWalkLength31 w : ℤ))) _ _

theorem nativeHochRawArityGauge_read31 (f : RawTerms31 L r) (w : Walk L x y) (h : w.deg+r=n) :
    rawCoeff31 (nativeHochRawArityGauge31 L r f) w h=nativeHochArityGauge31 (rawCoeff31 f) w h := by
  cases h
  exact rawTwistLM31_apply (k:=k) ((L.hom x y).X (w.deg+r)) _ _

theorem nativeHochRawArityGauge_involutive31 (f : RawTerms31 L r) :
    nativeHochRawArityGauge31 L r (nativeHochRawArityGauge31 L r f)=f := by
  funext x y w
  exact (nativeHochRawArityGauge_read31 (nativeHochRawArityGauge31 L r f) w rfl).trans
    ((congrArg (twist (r-(nativeHochWalkLength31 w : ℤ))) (nativeHochRawArityGauge_read31 f w rfl)).trans
      (nativeHochArityGauge_involutive31 (rawCoeff31 f) w rfl))

def nativeHochActualArityGaugeLM31 (L : Table.{u,max u v,w} k S) (r : ℤ) :
    multilinearTerms31 L r →ₗ[k] multilinearTerms31 L r :=
  ((nativeHochRawArityGauge31 L r).comp (multilinearTerms31 L r).subtype).codRestrict
    (multilinearTerms31 L r) (fun f => by
      change Multilinear (rawCoeff31 (nativeHochRawArityGauge31 L r f.val))
      have h : @Eq (TermsAt L r) (@rawCoeff31 k _ S L r (nativeHochRawArityGauge31 L r f.val))
          (@nativeHochArityGauge31 k _ S L r (rawCoeff31 f.val)) := by
        funext x y n w h
        exact nativeHochRawArityGauge_read31 f.val w h
      rw [h]
      intro x y z d j n v u hh
      exact nativeHochArityGauge_multilinear31 f.property v u hh)

def nativeHochActualArityGauge31 (L : Table.{u,max u v,w} k S) (r : ℤ) :
    multilinearTerms31 L r ≃ₗ[k] multilinearTerms31 L r :=
  let G := nativeHochActualArityGaugeLM31 L r
  let H : Function.Involutive G := fun f => Subtype.ext (nativeHochRawArityGauge_involutive31 f.val)
  LinearEquiv.ofBijective G ⟨H.injective,H.surjective⟩

theorem nativeHochActualArityGauge_read31 (f : multilinearTerms31 L r)
    (w : Walk L x y) (h : w.deg+r=n) :
    rawCoeff31 (nativeHochActualArityGauge31 L r f).val w h=nativeHochArityGauge31 (rawCoeff31 f.val) w h :=
  nativeHochRawArityGauge_read31 f.val w h

theorem nativeHochActualArityGauge_involutive31 (f : multilinearTerms31 L r) :
    nativeHochActualArityGauge31 L r (nativeHochActualArityGauge31 L r f)=f :=
  Subtype.ext (nativeHochRawArityGauge_involutive31 f.val)

#print axioms nativeHochRawArityGauge_read31
#print axioms nativeHochActualArityGauge31
#print axioms nativeHochActualArityGauge_read31
#print axioms nativeHochActualArityGauge_involutive31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
