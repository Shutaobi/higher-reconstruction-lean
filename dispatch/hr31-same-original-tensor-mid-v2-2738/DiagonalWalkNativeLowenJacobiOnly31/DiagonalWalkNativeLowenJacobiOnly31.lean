import HigherReconstruction.DiagonalWalkNativeLowenDerivation31
import HigherReconstruction.DiagonalWalkNativeBraceAdd31
import HigherReconstruction.DiagonalWalkNativeBraceZero31

/-! Negation of the literal original brace is internal, following
the independently proved coefficientwise addition and zero laws.
It need not be postulated as an extra Lowen premise. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {p q n : ℤ} {x y : S}
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 148000

theorem nativeCommNegLeft31 (f : TermsAt L (p+1)) {g : TermsAt L (q+1)}
    (hg : Multilinear g) (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    commutator (nativeTermsNeg31 f) g w h= -commutator f g w h := by
  have h₀ : @Eq (TermsAt L (p+1))
      (@nativeTermsAdd31 k _ S L (p+1) (@nativeTermsNeg31 k _ S L (p+1) (@f)) (@f))
      (@nativeZeroTerms31 k _ S L (p+1)) := by
    funext x y n w h
    exact neg_add_cancel (f w h)
  have hz : commutator (nativeTermsAdd31 (nativeTermsNeg31 f) f) g w h=0 := by
    rw [h₀]
    exact commutatorNativeZeroLeft31 hg w h
  have ha : commutator (nativeTermsNeg31 f) g w h+commutator f g w h=0 :=
    (commutatorNativeAddLeft31 hg w h).symm.trans hz
  calc
    _ = (commutator (nativeTermsNeg31 f) g w h+commutator f g w h)-commutator f g w h := by abel
    _ = _ := by rw [ha,zero_sub]

theorem nativeCommNegRight31 {f : TermsAt L (p+1)} (hf : Multilinear f) (g : TermsAt L (q+1))
    (w : Walk L x y) (h : w.deg+(p+q+1)=n) :
    commutator f (nativeTermsNeg31 g) w h= -commutator f g w h := by
  have h₀ : @Eq (TermsAt L (q+1))
      (@nativeTermsAdd31 k _ S L (q+1) (@nativeTermsNeg31 k _ S L (q+1) (@g)) (@g))
      (@nativeZeroTerms31 k _ S L (q+1)) := by
    funext x y n w h
    exact neg_add_cancel (g w h)
  have hz : commutator f (nativeTermsAdd31 (nativeTermsNeg31 g) g) w h=0 := by
    rw [h₀]
    exact commutatorNativeZeroRight31 hf w h
  have ha : commutator f (nativeTermsNeg31 g) w h+commutator f g w h=0 :=
    (commutatorNativeAddRight31 hf w h).symm.trans hz
  calc
    _ = (commutator f (nativeTermsNeg31 g) w h+commutator f g w h)-commutator f g w h := by abel
    _ = _ := by rw [ha,zero_sub]

/-- The reduced external Lowen statement: closure of the literal
commutator and its shifted Jacobi identity at the literal native μ. -/
structure LiteralLowenJacobi31 (L : Table.{u,v,w} k S) : Prop where
  bracketLinear : ∀ (p q : ℤ) (f : TermsAt L (p+1)) (g : TermsAt L (q+1)),
    Multilinear f → Multilinear g → Multilinear (commutator f g)
  jacobiMu : ∀ (p q : ℤ) (f : TermsAt L (p+1)) (g : TermsAt L (q+1)),
    Multilinear f → Multilinear g →
    ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+((p+q+1)+1)=n),
      nativeCommMu31 (commutator f g) w h =
        commutator (p:=p+1) (q:=q) (nativeCommMu31 f) g w (by omega) +
          DiagonalWeights.twist p (commutator (p:=p) (q:=q+1) f (nativeCommMu31 g) w (by omega))

def LiteralLowenJacobi31.withSigns (J : LiteralLowenJacobi31 L) : LiteralLowenMuLaw31 L where
  bracketLinear := J.bracketLinear
  negLeft p q f _ _ hg := by
    intro x y n w h
    exact nativeCommNegLeft31 (p:=p) (q:=q) f hg w h
  negRight p q _ g hf _ := by
    intro x y n w h
    exact nativeCommNegRight31 (p:=p) (q:=q) hf g w h
  jacobiMu := J.jacobiMu

#print axioms nativeCommNegLeft31
#print axioms nativeCommNegRight31
#print axioms LiteralLowenJacobi31.withSigns
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
