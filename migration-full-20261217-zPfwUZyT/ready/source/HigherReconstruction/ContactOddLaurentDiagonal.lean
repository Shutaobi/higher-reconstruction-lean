import HigherReconstruction.AbsoluteLaurentExact
import Mathlib.Algebra.Field.Power

/-! Exact discrete diagonal for the odd Laurent factor in Proposition 3.1.
At total degree n, the coordinate p records q_L^p q_R^(n-p).  Right
multiplication by q_L-q_R is the genuine signed difference from the
graded opposite algebra; after a diagonal sign automorphism this is the
checked discrete Laurent difference. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.OddLaurent
open Finsupp HigherReconstruction.AbsoluteFixture

variable {k : Type*} [Field k]

abbrev Pair := ℤ × ℤ

def pairMulSign (k : Type*) [Field k] (p q : Pair) : k :=
  (-1:k)^(p.2*(q.1+q.2))

theorem pair_sign_assoc (p q r : Pair) :
    pairMulSign k p q * pairMulSign k (p+q) r =
      pairMulSign k q r * pairMulSign k p (q+r) := by
  unfold pairMulSign
  rw [← zpow_add₀ (by norm_num : (-1:k) ≠ 0), ← zpow_add₀ (by norm_num : (-1:k) ≠ 0)]
  congr 1
  simp only [Prod.snd_add,Prod.fst_add]
  ring

def diagonalSign (n : ℤ) : Laurent k →ₗ[k] Laurent k :=
  Finsupp.lsum k (fun p : ℤ => ((-1:k)^(n-p)) • (Finsupp.lsingle p))

@[simp] theorem diagonalSign_single (n p : ℤ) (x : k) :
    diagonalSign n (Finsupp.single p x) = Finsupp.single p (((-1:k)^(n-p))*x) := by
  let L : ℤ → k →ₗ[k] Laurent k := fun p => ((-1:k)^(n-p)) • (Finsupp.lsingle p)
  have h := Finsupp.lsum_single k L p x
  simp [diagonalSign,L,Finsupp.smul_single,smul_eq_mul] at h ⊢

theorem diagonalSign_square (n : ℤ) (f : Laurent k) :
    diagonalSign n (diagonalSign n f) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single p x =>
    simp only [diagonalSign_single]
    have e : (-1:k)^(n-p) * (-1:k)^(n-p) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1:k) ≠ 0)]
      exact (show Even ((n-p)+(n-p)) from ⟨n-p,rfl⟩).neg_one_zpow
    rw [← mul_assoc,e,one_mul]

def rightDifference (n : ℤ) : Laurent k →ₗ[k] Laurent k := diffS.comp (diagonalSign n)

theorem rightDifference_is_signed (n p : ℤ) (x : k) :
    rightDifference n (Finsupp.single p x) =
      Finsupp.single (p+1) (pairMulSign k (p,n-p) (1,0)*x) -
        Finsupp.single p (pairMulSign k (p,n-p) (0,1)*x) := by
  simp [rightDifference, diffS_apply,pairMulSign]

theorem rightDifference_injective (n : ℤ) :
    Function.Injective (rightDifference (k:=k) n) :=
  diffS_injective.comp (fun a b h =>
    calc
      a = diagonalSign n (diagonalSign n a) := (diagonalSign_square n a).symm
      _ = diagonalSign n (diagonalSign n b) := congrArg (diagonalSign n) h
      _ = b := diagonalSign_square n b)

theorem rightDifference_exact (n : ℤ) (x : Laurent k) :
    atOne x = 0 ↔ ∃ y : Laurent k, rightDifference n y = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (diffS_exact x).mp h
    exact ⟨diagonalSign n y, by simp [rightDifference,diagonalSign_square,hy]⟩
  · rintro ⟨y,rfl⟩
    simp [rightDifference]

theorem augmentation_surjective : Function.Surjective (atOne (k:=k)) :=
  fun y => ⟨Finsupp.single 0 y, atOne_single _ _⟩

#print axioms pair_sign_assoc
#print axioms rightDifference_is_signed
#print axioms rightDifference_injective
#print axioms rightDifference_exact
end HigherReconstruction.ContactFormal.OddLaurent
