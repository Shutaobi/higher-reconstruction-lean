import HigherReconstruction.DiagonalBRTVCWOmegaCupActualOrdinaryCut31
import HigherReconstruction.DiagonalBRTVCWOmegaCupTransitionLeftReindex31

/-! Exactly one cut survives when an actual ordinary Theta is a
factor of the entire bounded sum. The other cuts vanish by
the actual Theta higher-arity vanishing. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open DiagonalTower (Chain)
open BoundedSingularStage (Carrier idx)
open BoundedTheta (thetaChain)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

private theorem ordinary_cast_cut_zero31 (A C : BoundedCoh R) (q i : ℤ) (v : ℕ)
    {m n : ℕ} (h : m = n) :
    cast (congrArg (fun a : ℕ => RowAt k (A.term i) (C.term (idx q a v i)) a v) h)
      (0 : RowAt k (A.term i) (C.term (idx q m v i)) m v) = 0 := by
  cases h
  rfl

theorem cupCutAtArity_postTheta_zero31 (r : ℤ) (t n : ℕ)
    (a : Carrier k A B t r) (f : Chain B.cochain C.cochain) (i : ℤ) (j : Fin (n+1))
    (hne : j ≠ Fin.last n) :
    cupCutAtArity31 k r 0 t 0 n a (thetaChain k (A:=B) (B:=C) f) i j = 0 := by
  have hm : n-j.val ≠ 0 := by
    intro h
    have hj := j.isLt
    exact hne (Fin.ext (show j.val=n by omega))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hz : boundedCupCut31 k r 0 t 0 j.val (n-j.val) a (thetaChain k (A:=B) (B:=C) f) i = 0 := by
    rw [hm]
    exact boundedCupCut_postTheta_positive31 k r j.val m t a f i
  unfold cupCutAtArity31
  rw [hz]
  exact ordinary_cast_cut_zero31 k A C (r+0) i (t+0)
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))

theorem cupCutAtArity_preTheta_zero31 (s : ℤ) (t n : ℕ)
    (f : Chain A.cochain B.cochain) (b : Carrier k B C t s) (i : ℤ) (j : Fin (n+1))
    (hne : j ≠ 0) :
    cupCutAtArity31 k 0 s 0 t n (thetaChain k (A:=A) (B:=B) f) b i j = 0 := by
  have hp : j.val ≠ 0 := fun h => hne (Fin.ext h)
  obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have hz : boundedCupCut31 k 0 s 0 t j.val (n-j.val) (thetaChain k (A:=A) (B:=B) f) b i = 0 := by
    generalize hj : j.val = jv at hp ⊢
    rw [hp]
    exact boundedCupCut_preTheta_positive31 k s p (n-(p+1)) t f b i
  unfold cupCutAtArity31
  rw [hz]
  exact ordinary_cast_cut_zero31 k A C (0+s) i (0+t)
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))

theorem boundedCupStage_postTheta_unique31 (r : ℤ) (t n : ℕ)
    (a : Carrier k A B t r) (f : Chain B.cochain C.cochain) (i : ℤ) :
    boundedCupStage31 k r 0 t 0 a (thetaChain k (A:=B) (B:=C) f) n i =
      boundedCupCut31 k r 0 t 0 n 0 a (thetaChain k (A:=B) (B:=C) f) i := by
  unfold boundedCupStage31
  calc
    _ = cupCutAtArity31 k r 0 t 0 n a (thetaChain k (A:=B) (B:=C) f) i (Fin.last n) := by
      refine Finset.sum_eq_single (Fin.last n) ?_ ?_
      · intro j _ hj
        exact cupCutAtArity_postTheta_zero31 k r t n a f i j hj
      · simp
    _ = _ :=
      boundedCupCut_both_rebase_eq31 k r 0 t 0 (rfl : (Fin.last n).val=n) (Nat.sub_self n)
        (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.last n).isLt)) (rfl : n+0=n)
        (rfl : t+0=t+0) a (thetaChain k (A:=B) (B:=C) f) i

theorem boundedCupStage_preTheta_unique31 (s : ℤ) (t n : ℕ)
    (f : Chain A.cochain B.cochain) (b : Carrier k B C t s) (i : ℤ) :
    boundedCupStage31 k 0 s 0 t (thetaChain k (A:=A) (B:=B) f) b n i =
      cupRowRebaseBoth31 k (0+s) i (Nat.zero_add n) (rfl : 0+t=0+t)
        (boundedCupCut31 k 0 s 0 t 0 n (thetaChain k (A:=A) (B:=B) f) b i) := by
  unfold boundedCupStage31
  let j : Fin (n+1) := 0
  calc
    _ = cupCutAtArity31 k 0 s 0 t n (thetaChain k (A:=A) (B:=B) f) b i j := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro l _ hl
        exact cupCutAtArity_preTheta_zero31 k s t n f b i l hl
      · simp
    _ = _ :=
      boundedCupCut_both_rebase_eq31 k 0 s 0 t (rfl : j.val=0) (Nat.sub_zero n)
        (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) (Nat.zero_add n)
        (rfl : 0+t=0+t) (thetaChain k (A:=A) (B:=B) f) b i

#print axioms cupCutAtArity_postTheta_zero31
#print axioms cupCutAtArity_preTheta_zero31
#print axioms boundedCupStage_postTheta_unique31
#print axioms boundedCupStage_preTheta_unique31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
