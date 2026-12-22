import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocBoundedTripleRebase31
import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocBoundedSums31
import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocFinReindex31

/-! Associativity of the whole actual bounded convolution, using
the two finite ordered-triple indices. The term outside a valid
cut is zero only to make the common indexing function total; all
terms in both actual sums satisfy the original length equality. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedSingularStage (Carrier idx)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

def cupTripleCarrierRebase31 {q q' : ℤ} {t t' : ℕ} (eq : q=q') (et : t=t')
    (f : Carrier k A D t q) : Carrier k A D t' q' :=
  cupStageRebase31 k q' et (cast (congrArg (Carrier k A D t) eq) f)

theorem cupTripleCarrierRebase_at31 {q q' : ℤ} {t t' : ℕ} (eq : q=q') (et : t=t')
    (f : Carrier k A D t q) (n : ℕ) (i : ℤ) :
    cupTripleCarrierRebase31 k eq et f n i =
      cupTripleRowRebase31 k eq (rfl : n=n) et i (f n i) := by
  cases eq
  cases et
  rfl

private def commonTripleCut31 (r s q : ℤ) (t uₒ v n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ)
    (p m l : ℕ) : RowAt k (A.term i) (D.term (idx (r+(s+q)) n (t+(uₒ+v)) i)) n (t+(uₒ+v)) :=
  if h : p+(m+l)=n then
    cupRowRebaseBoth31 k (r+(s+q)) i h (rfl : t+(uₒ+v)=t+(uₒ+v))
      (boundedCupTripleRight31 k r s q p m l t uₒ v a b c i)
  else 0

private theorem commonTripleCut_read31 (r s q : ℤ) (t uₒ v n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ)
    (p m l : ℕ) (h : p+(m+l)=n) :
    commonTripleCut31 k r s q t uₒ v n a b c i p m l =
      cupRowRebaseBoth31 k (r+(s+q)) i h (rfl : t+(uₒ+v)=t+(uₒ+v))
        (boundedCupTripleRight31 k r s q p m l t uₒ v a b c i) := dif_pos h

theorem boundedCupStage_assoc31 (r s q : ℤ) (t uₒ v : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) :
    cupTripleCarrierRebase31 k (add_assoc r s q) (Nat.add_assoc t uₒ v)
      (boundedCupStage31 k (r+s) q (t+uₒ) v (boundedCupStage31 k r s t uₒ a b) c) =
    boundedCupStage31 k r (s+q) t (uₒ+v) a (boundedCupStage31 k s q uₒ v b c) := by
  funext n i
  let F := commonTripleCut31 k r s q t uₒ v n a b c i
  calc
    _ = ∑ j : Fin (n+1), ∑ z : Fin (j.val+1), F z.val (j.val-z.val) (n-j.val) := by
      rw [cupTripleCarrierRebase_at31,boundedCupTripleLeft_sum31,cupTripleRowRebase_sum31]
      apply Finset.sum_congr rfl
      intro j _
      rw [cupTripleRowRebase_sum31]
      apply Finset.sum_congr rfl
      intro z _
      have e : z.val+((j.val-z.val)+(n-j.val))=n :=
        (Nat.add_assoc z.val (j.val-z.val) (n-j.val)).symm.trans (tripleLeftArity31 n j z)
      change _ = commonTripleCut31 k r s q t uₒ v n a b c i z.val (j.val-z.val) (n-j.val)
      rw [commonTripleCut_read31 k r s q t uₒ v n a b c i z.val (j.val-z.val) (n-j.val) e,
        cupTripleRowRebase_arity_after31]
      exact boundedCupTriple_rebase_assoc31 k r s q z.val (j.val-z.val) (n-j.val) n t uₒ v e a b c i
    _ = ∑ j : Fin (n+1), ∑ z : Fin ((n-j.val)+1), F j.val z.val ((n-j.val)-z.val) :=
      cupTriple_sum_reindex31 n F
    _ = _ := by
      rw [boundedCupTripleRight_sum31]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro z _
      exact commonTripleCut_read31 k r s q t uₒ v n a b c i j.val z.val ((n-j.val)-z.val)
        (tripleRightArity31 n j z)

#print axioms cupTripleCarrierRebase_at31
#print axioms boundedCupStage_assoc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
