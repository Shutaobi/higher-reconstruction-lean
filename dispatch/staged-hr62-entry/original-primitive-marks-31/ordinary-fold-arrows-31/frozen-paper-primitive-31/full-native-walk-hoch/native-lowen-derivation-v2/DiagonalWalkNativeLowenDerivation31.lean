import HigherReconstruction.DiagonalWalkNativeDifferentialComm31
import HigherReconstruction.DiagonalWalkMultilinearDiff31

/-! An exact, statement-level Lowen input for the actual signed native
brace. The input is on coefficients, not on Hochschild cohomology or
on a replacement model. The native differential Leibniz identity is
proved from Jacobi and the actual structural cochain. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {p q r n : ℤ} {x y : S}
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000

def nativeTermsNeg31 (f : TermsAt L r) : TermsAt L r := fun w h => -f w h

def nativeTermsDiff31 (f : TermsAt L r) : TermsAt L (r+1) :=
  rawCoeff31 (rawDiff31 L r (rawOfTerms31 f))

def nativeCommMu31 (f : TermsAt L (p+1)) : TermsAt L ((p+1)+1) :=
  fun w h => commutator (nativeStructure31 L) f w (by omega)

theorem nativeTermsNeg31_multilinear {f : TermsAt L r} (hf : Multilinear f) :
    Multilinear (nativeTermsNeg31 f) := by
  intro x y z d j n v u h
  obtain ⟨M,hM⟩ := hf (p:=j) (n:=n) v u h
  exact ⟨-M,fun a => congrArg Neg.neg (hM a)⟩

theorem nativeTermsDiff31_multilinear {f : TermsAt L r} (hf : Multilinear f) :
    Multilinear (nativeTermsDiff31 f) := by
  apply rawDiff31_multilinear
  have E : @Eq (TermsAt L r) (@rawCoeff31 k _ S L r (rawOfTerms31 f)) (@f) :=
    rawCoeff_rawOfTerms31 f
  rw [E]
  exact @hf

theorem nativeTermsDiff_mu_read31 (f : TermsAt L (p+1)) (hf : Multilinear f)
    (w : Walk L x y) (h : w.deg+((p+1)+1)=n) :
    nativeTermsDiff31 f w h = -nativeCommMu31 f w h := by
  have E : @Eq (TermsAt L (p+1)) (@rawCoeff31 k _ S L (p+1) (rawOfTerms31 f)) (@f) :=
    rawCoeff_rawOfTerms31 f
  have hf' : Multilinear (rawCoeff31 (rawOfTerms31 f)) := by rw [E];exact hf
  exact (rawDiffNativeComm31 (rawOfTerms31 f) hf' w h).trans
    (congrArg (fun F : TermsAt L (p+1) => -commutator (nativeStructure31 L) F w (by omega)) E)

theorem nativeTermsDiff_mu_eq31 (f : TermsAt L (p+1)) (hf : Multilinear f) :
    @Eq (TermsAt L ((p+1)+1)) (@nativeTermsDiff31 k _ S L (p+1) (@f))
      (@nativeTermsNeg31 k _ S L ((p+1)+1) (@nativeCommMu31 k _ S L p (@f))) := by
  funext x y n w h
  exact nativeTermsDiff_mu_read31 f hf w h

theorem nativeCommMu31_multilinear {f : TermsAt L (p+1)} (hf : Multilinear f) :
    Multilinear (nativeCommMu31 f) := by
  have hh : @Eq (TermsAt L ((p+1)+1))
      (@nativeTermsNeg31 k _ S L ((p+1)+1) (@nativeTermsDiff31 k _ S L (p+1) (@f)))
      (@nativeCommMu31 k _ S L p (@f)) := by
    funext x y n w h
    change -nativeTermsDiff31 f w h=nativeCommMu31 f w h
    rw [nativeTermsDiff_mu_read31 f hf,neg_neg]
  have hd : Multilinear (nativeTermsDiff31 f) :=
    nativeTermsDiff31_multilinear (f:=f) hf
  have hm : Multilinear (nativeTermsNeg31 (nativeTermsDiff31 f)) :=
    nativeTermsNeg31_multilinear (f:=nativeTermsDiff31 f) hd
  rw [hh] at hm
  exact @hm

/-- Lowen's ordinary suspended Hochschild brace on the product over all
composable arities (including 0), §§2.2–2.3: its commutator is multilinear,
additive (here only the two signs are needed), and satisfies shifted
Jacobi. The only Jacobi instance needed here has first input the
literal native structural cochain. -/
structure LiteralLowenMuLaw31 (L : Table.{u,v,w} k S) : Prop where
  bracketLinear : ∀ (p q : ℤ) (f : TermsAt L (p+1)) (g : TermsAt L (q+1)),
    Multilinear f → Multilinear g → Multilinear (commutator f g)
  negLeft : ∀ (p q : ℤ) (f : TermsAt L (p+1)) (g : TermsAt L (q+1)),
    Multilinear f → Multilinear g →
    ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+(p+q+1)=n),
      commutator (nativeTermsNeg31 f) g w h= -commutator f g w h
  negRight : ∀ (p q : ℤ) (f : TermsAt L (p+1)) (g : TermsAt L (q+1)),
    Multilinear f → Multilinear g →
    ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+(p+q+1)=n),
      commutator f (nativeTermsNeg31 g) w h= -commutator f g w h
  jacobiMu : ∀ (p q : ℤ) (f : TermsAt L (p+1)) (g : TermsAt L (q+1)),
    Multilinear f → Multilinear g →
    ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+((p+q+1)+1)=n),
      nativeCommMu31 (commutator f g) w h =
        commutator (p:=p+1) (q:=q) (nativeCommMu31 f) g w (by omega) +
          twist p (commutator (p:=p) (q:=q+1) f (nativeCommMu31 g) w (by omega))

theorem nativeTermsDiff_comm31 (Lw : LiteralLowenMuLaw31 L)
    (f : TermsAt L (p+1)) (g : TermsAt L (q+1)) (hf : Multilinear f) (hg : Multilinear g)
    (w : Walk L x y) (h : w.deg+((p+q+1)+1)=n) :
    nativeTermsDiff31 (commutator f g) w h =
      commutator (p:=p+1) (q:=q) (nativeTermsDiff31 f) g w (by omega) +
        twist p (commutator (p:=p) (q:=q+1) f (nativeTermsDiff31 g) w (by omega)) := by
  let A := commutator (p:=p+1) (q:=q) (nativeCommMu31 f) g w (by omega : w.deg+((p+1)+q+1)=n)
  let B := commutator (p:=p) (q:=q+1) f (nativeCommMu31 g) w (by omega : w.deg+(p+(q+1)+1)=n)
  have hA := Lw.negLeft (p+1) q (nativeCommMu31 f) g (nativeCommMu31_multilinear hf) hg w
    (show w.deg+((p+1)+q+1)=n by omega)
  have hB := Lw.negRight p (q+1) f (nativeCommMu31 g) hf (nativeCommMu31_multilinear hg) w
    (show w.deg+(p+(q+1)+1)=n by omega)
  calc
    _ = -nativeCommMu31 (commutator f g) w h :=
      nativeTermsDiff_mu_read31 _ (Lw.bracketLinear p q f g hf hg) w h
    _ = -(A+twist p B) := congrArg Neg.neg (Lw.jacobiMu p q f g hf hg w h)
    _ = -A+twist p (-B) := by rw [neg_add,nativeTwist_neg31]
    _ = _ := by
      rw [nativeTermsDiff_mu_eq31 f hf,nativeTermsDiff_mu_eq31 g hg]
      exact congrArg₂ (·+·) hA.symm (congrArg (twist p) hB.symm)

#print axioms nativeTermsNeg31_multilinear
#print axioms nativeTermsDiff31_multilinear
#print axioms nativeTermsDiff_mu_read31
#print axioms nativeTermsDiff_mu_eq31
#print axioms nativeCommMu31_multilinear
#print axioms nativeTermsDiff_comm31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
