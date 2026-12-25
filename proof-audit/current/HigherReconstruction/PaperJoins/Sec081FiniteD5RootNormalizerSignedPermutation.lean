import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The elementary finite D5 root-normalizer calculation underlying the
marked Cartan choice. A complex norm-one vector with integral pairings
against the actual roots e_i±e_j is a signed standard vector. This does
not assume the conclusion of the normalizer argument. The pairings are
integral for any isometry preserving the D5 root set (its inverse sends
each e_i±e_j to a root with integral entries). -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.KMActualCartan81
open scoped BigOperators
set_option autoImplicit false

private theorem integerSquareAtLeastOneOfNonzero81 (z : ℤ) (h : z ≠ 0) :
    1 ≤ z ^ 2 := by
  have hp : 0 < z ^ 2 := sq_pos_of_ne_zero h
  omega

private theorem integralD5NormOneHasAxis81 (w : Fin 5 → ℤ)
    (hs : (∑ i, w i ^ 2) = 1) :
    ∃ j : Fin 5, (w j = 1 ∨ w j = -1) ∧ ∀ i, i ≠ j → w i = 0 := by
  classical
  have hj : ∃ j : Fin 5, w j ≠ 0 := by
    by_contra h
    have hz (i : Fin 5) : w i = 0 := by
      by_contra hne
      exact h ⟨i,hne⟩
    simp [hz] at hs
  obtain ⟨j,hj⟩ := hj
  have hpos := integerSquareAtLeastOneOfNonzero81 (w j) hj
  have rest (i : Fin 5) (hne : i ≠ j) : w i = 0 := by
    by_contra hi
    have hipos := integerSquareAtLeastOneOfNonzero81 (w i) hi
    have hle : w i ^ 2 ≤ ∑ k ∈ (Finset.univ : Finset (Fin 5)).erase j,w k ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (w k))
        (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ i⟩)
    have hle₁ : w i ^ 2 + w j ^ 2 ≤ 1 := by
      calc
        _ ≤ (∑ k ∈ (Finset.univ : Finset (Fin 5)).erase j,w k ^ 2) + w j ^ 2 :=
          add_le_add_right hle _
        _ = 1 := (Finset.sum_erase_add (Finset.univ : Finset (Fin 5))
          (fun k => w k ^ 2) (Finset.mem_univ j)).trans hs
    have hge : (2:ℤ) ≤ w i ^ 2 + w j ^ 2 := by
      exact add_le_add hipos hpos
    exact (by decide : ¬ ((2:ℤ)≤1)) (hge.trans hle₁)
  have hs₁ : (∑ i : Fin 5, w i ^ 2) = w j ^ 2 := by
    apply Finset.sum_eq_single j
    · intro i _ hi
      simp [rest i hi]
    · simp
  have hj₁ : w j ^ 2 = 1 := hs₁.symm.trans hs
  have hm : (w j - 1)*(w j + 1)=0 := by nlinarith [hj₁]
  have hj' : w j = 1 ∨ w j = -1 := by
    rcases mul_eq_zero.mp hm with a|a
    · exact Or.inl (sub_eq_zero.mp a)
    · right
      omega
  exact ⟨j,hj',rest⟩

/-- Five coordinates are essential: the four-half-integer case cannot
have norm one in rank five. Avoid a parity argument by first proving
some coordinate is zero and then applying a root difference through it. -/
theorem complexD5IntegralRootPairingsNormOneHasSignedAxis81
    (a : Fin 5 → ℂ) (hnorm : (∑ i,a i ^ 2)=1)
    (hplus : ∀ i j : Fin 5, i ≠ j → ∃ m : ℤ, a i+a j=(m:ℂ))
    (hminus : ∀ i j : Fin 5, i ≠ j → ∃ m : ℤ, a i-a j=(m:ℂ)) :
    ∃ (j : Fin 5) (s : ℤ), (s=1 ∨ s= -1) ∧
      ∀ i : Fin 5, a i = if i=j then (s:ℂ) else 0 := by
  classical
  have hd (i : Fin 5) : ∃ z : ℤ, (z:ℂ)=2*a i := by
    let j : Fin 5 := i+1
    have hij : i ≠ j := by
      dsimp [j]
      fin_cases i <;> decide
    obtain ⟨m,hm⟩ := hplus i j hij
    obtain ⟨n,hn⟩ := hminus i j hij
    refine ⟨m+n,?_⟩
    push_cast
    rw [← hm,← hn]
    ring
  choose z hz using hd
  have hzsumC : (((∑ i : Fin 5,z i ^ 2):ℤ):ℂ)=4 := by
    change (Int.castRingHom ℂ) (∑ i : Fin 5,z i ^ 2) = _
    rw [map_sum]
    have hzPow (i : Fin 5) : (Int.castRingHom ℂ) (z i ^ 2) = 4*a i ^ 2 := by
      rw [map_pow]
      change (z i:ℂ)^2 = _
      rw [hz]
      ring
    simp_rw [hzPow]
    rw [← Finset.mul_sum,hnorm,mul_one]
  have hzsum : (∑ i : Fin 5,z i ^ 2)=4 := by exact_mod_cast hzsumC
  have zero : ∃ i : Fin 5,z i=0 := by
    by_contra h
    have pos (i : Fin 5) : 1 ≤ z i ^ 2 :=
      integerSquareAtLeastOneOfNonzero81 (z i) (fun a => h ⟨i,a⟩)
    have hle : (∑ _i : Fin 5,(1:ℤ)) ≤ ∑ i : Fin 5,z i ^ 2 :=
      Finset.sum_le_sum (fun i _ => pos i)
    rw [hzsum] at hle
    norm_num [Fin.sum_univ_succ] at hle
  obtain ⟨i₀,hi₀⟩ := zero
  have ha₀ : a i₀=0 := by
    have h := hz i₀
    rw [hi₀,Int.cast_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  have hall (i : Fin 5) : ∃ m : ℤ,a i=(m:ℂ) := by
    by_cases heq : i=i₀
    · subst i
      exact ⟨0,by simpa using ha₀⟩
    · obtain ⟨m,hm⟩ := hminus i i₀ heq
      exact ⟨m,by simpa [ha₀] using hm⟩
  choose w hw using hall
  have hsumC : (((∑ i : Fin 5,w i ^ 2):ℤ):ℂ)=1 := by
    change (Int.castRingHom ℂ) (∑ i : Fin 5,w i ^ 2) = _
    rw [map_sum]
    have hwPow (i : Fin 5) : (Int.castRingHom ℂ) (w i ^ 2) = a i ^ 2 := by
      rw [map_pow]
      change (w i:ℂ)^2 = _
      rw [← hw i]
    simpa only [hwPow] using hnorm
  have hsum : (∑ i : Fin 5,w i ^ 2)=1 := by exact_mod_cast hsumC
  obtain ⟨j,hs,rest⟩ := integralD5NormOneHasAxis81 w hsum
  refine ⟨j,w j,hs,?_⟩
  intro i
  by_cases heq : i=j
  · subst i
    simpa using hw j
  · simp [heq,hw i,rest i heq]

/-- A normalized root-system automorphism, read columnwise, is an actual
signed permutation matrix. Its all-root integral pairing conditions are
not weaker than or summaries of the intended signed permutation result. -/
theorem complexD5IsometricRootNormalizerColumnsAreSignedPermutation81
    (L : Fin 5 → Fin 5 → ℂ)
    (hnorm : ∀ j : Fin 5,(∑ i,L i j ^ 2)=1)
    (horth : ∀ j j' : Fin 5, j ≠ j' → (∑ i,L i j * L i j')=0)
    (hplus : ∀ j p q : Fin 5, p ≠ q → ∃ m : ℤ, L p j+L q j=(m:ℂ))
    (hminus : ∀ j p q : Fin 5, p ≠ q → ∃ m : ℤ, L p j-L q j=(m:ℂ)) :
    ∃ (f : Fin 5 → Fin 5) (s : Fin 5 → ℤ),
      Function.Bijective f ∧ (∀ j,s j=1 ∨ s j= -1) ∧
      ∀ i j, L i j=if i=f j then (s j:ℂ) else 0 := by
  classical
  have hex (j : Fin 5) :=
    complexD5IntegralRootPairingsNormOneHasSignedAxis81
      (fun i => L i j) (hnorm j) (hplus j) (hminus j)
  choose f s hs hL using hex
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hn
    have h₁ : ∑ i : Fin 5, L i a*L i b = (s a:ℂ)*(s b:ℂ) := by
      rw [Finset.sum_eq_single (f a)]
      · simp [hL,hab]
      · intro i _ hi
        simp [hL,hi]
      · simp
    have hz : ((s a:ℤ):ℂ)*((s b:ℤ):ℂ)=0 := h₁.symm.trans (horth a b hn)
    have hza : (s a:ℂ) ≠ 0 := by
      rcases hs a with ha|ha <;> simp [ha]
    have hzb : (s b:ℂ) ≠ 0 := by
      rcases hs b with hb|hb <;> simp [hb]
    exact (mul_ne_zero hza hzb) hz
  exact ⟨f,s,⟨hinj,Finite.surjective_of_injective hinj⟩,hs,fun i j => hL j i⟩

#print axioms complexD5IntegralRootPairingsNormOneHasSignedAxis81
#print axioms complexD5IsometricRootNormalizerColumnsAreSignedPermutation81
end HigherReconstruction.D5ActualAffine.KMActualCartan81
end
