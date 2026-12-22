import HigherReconstruction.DiagonalWalkNativeLowenDerivation31
import HigherReconstruction.DiagonalWalkNativeBraceZero31

/-! The original commutator of two actual native closed cocycles is
an actual native closed cocycle.  This uses the derived sign law
and literal zero insertions, not an assumed cohomology bracket. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {p q r : ℤ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

theorem nativeTermsDiff_closed31 (f : TermsAt L r) :
    Closed f ↔ @Eq (TermsAt L (r+1)) (@nativeTermsDiff31 k _ S L r (@f))
      (@nativeZeroTerms31 k _ S L (r+1)) := by
  have E : @Eq (TermsAt L r) (@rawCoeff31 k _ S L r (rawOfTerms31 f)) (@f) :=
    rawCoeff_rawOfTerms31 f
  constructor
  · intro h
    have hF : Closed (rawCoeff31 (rawOfTerms31 f)) := by rw [E];exact h
    have hd := (rawDiff31_eq_zero_iff (rawOfTerms31 f)).mpr hF
    funext x y n w h
    change rawCoeffEval31 w h (rawDiff31 L r (rawOfTerms31 f))=0
    rw [hd,map_zero]
  · intro h
    have hd : rawDiff31 L r (rawOfTerms31 f)=0 := by
      funext x y w
      have e : w.deg+(r+1)=w.deg+(r+1) := rfl
      have hh : nativeTermsDiff31 f w e = nativeZeroTerms31 (L:=L) w e :=
        congrArg (fun F : TermsAt L (r+1) => F w e) h
      exact hh
    have hF : Closed (rawCoeff31 (rawOfTerms31 f)) := by
      intro x y n w hw
      exact (rawDiff31_eq_zero_iff (rawOfTerms31 f)).mp hd w hw
    rw [E] at hF
    exact @hF

def nativeWalkCycleBracket31 (Lw : LiteralLowenMuLaw31 L)
    (c : Cycle L (p+1)) (d : Cycle L (q+1)) : Cycle L (p+q+1) where
  terms := commutator c.terms d.terms
  linear := Lw.bracketLinear p q c.terms d.terms c.linear d.linear
  cycle := by
    apply (nativeTermsDiff_closed31 _).mpr
    funext x y n w h
    change nativeTermsDiff31 (commutator c.terms d.terms) w h=0
    have hc := (nativeTermsDiff_closed31 c.terms).mp c.cycle
    have hd := (nativeTermsDiff_closed31 d.terms).mp d.cycle
    have h₁ : commutator (p:=p+1) (q:=q) (nativeTermsDiff31 c.terms) d.terms w
        (by omega : w.deg+((p+1)+q+1)=n)=0 := by
      rw [hc]
      exact commutatorNativeZeroLeft31 d.linear w (by omega)
    have h₂ : commutator (p:=p) (q:=q+1) c.terms (nativeTermsDiff31 d.terms) w
        (by omega : w.deg+(p+(q+1)+1)=n)=0 := by
      rw [hd]
      exact commutatorNativeZeroRight31 c.linear w (by omega)
    rw [nativeTermsDiff_comm31 Lw c.terms d.terms c.linear d.linear w h,h₁,h₂]
    simp [twist]

theorem nativeWalkCycleBracket31_read (Lw : LiteralLowenMuLaw31 L)
    (c : Cycle L (p+1)) (d : Cycle L (q+1)) {x y : S} {n : ℤ}
    (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    (nativeWalkCycleBracket31 Lw c d).terms w h=commutator c.terms d.terms w h := rfl

#print axioms nativeTermsDiff_closed31
#print axioms nativeWalkCycleBracket31
#print axioms nativeWalkCycleBracket31_read
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
