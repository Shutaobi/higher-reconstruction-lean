import HigherReconstruction.PaperJoins.Sec081OriginalPositiveKarPathSpanAndJointCharacterKernelNil25
import HigherReconstruction.PaperJoins.Sec081OldKarSixProjectorsPlusAllPositivePathsFromTenArrowGenerators

/-! A nonzero ordinary quotient deleting the ACTUAL extending vertex
detects one of the original five nonfree vertex characters, with no scalar
origin assumption. The proof uses the original finite Dynkin deletion's
twelve-letter bound. It does not guess the centre coordinates or any
character of the physical quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending
open HigherReconstruction.BalancedModel
universe u
variable {K A Q : Type u} [Field K] [Ring A] [Algebra K A] [Ring Q] [Nontrivial Q] [Algebra K Q]
variable (H : Extended (fun _ => (0:K)) A)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

omit [Nontrivial Q] in
private theorem actualDeletedQuotientLongWordsZero81
    (q : A→ₐ[K] Q) (free : q (H.E none)=0)
    (w : List (Sum Bool Edge)) (hw : 12≤w.length) : q (originalClosedKarWord81 H w)=0 := by
  have kill (x : A) (hx : out K (H.E none) x=0) : q x=0 := by
    exact (at_none H).sums (fun t => q t=0) (map_zero q)
      (fun b c => by simp [free])
      (fun s t hs ht => by
        change q s=0 at hs
        change q t=0 at ht
        rw [map_add,hs,ht,zero_add]) x hx
  exact kill _ (originalActualFreeDeletionKillsTwelveLetters81 H w hw)

omit [Nontrivial Q] in
private theorem actualDeletedPositiveNil12_81 (q : A→ₐ[K] Q) (free : q (H.E none)=0)
    {x : A} (hx : x∈originalOldPositivePieces81 H 1) : (q x)^12=0 := by
  have hp : ∀ n : ℕ, x^(n+1) ∈ originalOldPositivePieces81 H (n+1) := by
    intro n
    induction n with
    | zero => simpa only [zero_add,pow_one] using hx
    | succ n ih =>
      rw [pow_succ]
      exact originalOldPositivePiecesMul81 H ih hx
  have vanish : originalOldPositivePieces81 H 12 ≤ LinearMap.ker q.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro z ⟨w,hw,rfl⟩
    exact actualDeletedQuotientLongWordsZero81 H q free w hw
  rw [←map_pow]
  exact vanish (hp 11)

private theorem actualJointKernelLiesInOriginalPositiveSpan81
    (gen : Algebra.adjoin K (originalZeroCartanKarGenerators81 H)=⊤)
    (χ : Option V→A→ₐ[K] K)
    (mark : ∀ j v, χ j (H.E v)=if v=j then 1 else 0)
    (arrow : ∀ j l, χ j (originalClosedKarLetter81 H l)=0)
    (x : A) (hx : ∀ j, χ j x=0) : x∈originalOldPositivePieces81 H 1 := by
  have ex : ∃ a : Option V→K, x - ∑ j, a j • H.E j ∈ originalOldPositivePieces81 H 1 :=
    originalExactSixVertexPlusPositiveWordExpansion81 H gen x
  obtain ⟨a,ha⟩ := ex
  have pos (j : Option V) : originalOldPositivePieces81 H 1 ≤ LinearMap.ker (χ j).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro z ⟨w,hw,rfl⟩
    cases w with
    | nil => simp at hw
    | cons g w =>
      change χ j (originalClosedKarLetter81 H g * originalClosedKarWord81 H w)=0
      rw [map_mul,arrow,zero_mul]
  have az (i : Option V) : a i=0 := by
    have h : χ i (x-∑ j,a j • H.E j)=0 := pos i ha
    have rd : χ i (∑ j,a j • H.E j)=a i := by
      rw [map_sum,Finset.sum_eq_single i]
      · rw [map_smul,mark]
        simp
      · intro j _ hj
        simp only [map_smul,mark,if_neg hj,smul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    simpa only [map_sub,hx,rd,zero_sub,neg_eq_zero] using h
  simpa only [az,zero_smul,Finset.sum_const_zero,sub_zero] using ha

/-- One original vertex character annihilates the ENTIRE kernel of
the actual nonzero map which deletes the distinguished free summand.
No surjectivity of q needed for this step. -/
theorem originalNonzeroDeletedQuotientHasAnOriginalVertexCharacter81
    (gen : Algebra.adjoin K (originalZeroCartanKarGenerators81 H)=⊤)
    (χ : Option V→A→ₐ[K] K)
    (mark : ∀ j v, χ j (H.E v)=if v=j then 1 else 0)
    (arrow : ∀ j l, χ j (originalClosedKarLetter81 H l)=0)
    (q : A→ₐ[K] Q) (free : q (H.E none)=0) :
    ∃ i : Option V, i≠none ∧ ∀ x : A, q x=0 → χ i x=0 := by
  classical
  by_contra absent
  have witness (j : Option V) : ∃ x : A, q x=0 ∧ χ j x≠0 := by
    by_cases jfree : j=none
    · subst j
      exact ⟨H.E none,free,by rw [mark,if_pos rfl]; exact one_ne_zero⟩
    · by_contra hm
      apply absent
      exact ⟨j,jfree,fun x hx => by
        by_contra hn
        exact hm ⟨x,hx,hn⟩⟩
  choose z hz hn using witness
  let y : A := ∑ j, (χ j (z j))⁻¹ • (H.E j*z j)
  have qy : q y=0 := by
    simp [y,hz]
  have cy (i : Option V) : χ i y=1 := by
    unfold y
    rw [map_sum,Finset.sum_eq_single i]
    · rw [map_smul,map_mul,mark]
      simpa using inv_mul_cancel₀ (hn i)
    · intro j _ hj
      rw [map_smul,map_mul,mark,if_neg hj,zero_mul,smul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have pos : 1-y ∈ originalOldPositivePieces81 H 1 :=
    actualJointKernelLiesInOriginalPositiveSpan81 H gen χ mark arrow (1-y)
      (fun j => by rw [map_sub,map_one,cy,sub_self])
  have vanish := actualDeletedPositiveNil12_81 H q free pos
  rw [map_sub,map_one,qy,sub_zero,one_pow] at vanish
  exact one_ne_zero vanish

/-- Here q is the actual central closed ordinary quotient of that same
K⊗Cartan Γ. The scalar structure on the old algebra is the actual
Ambient action, not an independent centre identified by a Morita equivalence.
The kernel condition is obtained from q, not postulated for χ. -/
theorem originalAllCharacterScalarReadsFromActualNonzeroDeletedFibre81
    {S : Type u} [CommRing S] (s : S→+* A) (res : S→+* K)
    (central : ∀ r a, s r*a=a*s r)
    (gen : Algebra.adjoin K (originalZeroCartanKarGenerators81 H)=⊤)
    (χ : Option V→A→ₐ[K] K)
    (mark : ∀ j v, χ j (H.E v)=if v=j then 1 else 0)
    (arrow : ∀ j l, χ j (originalClosedKarLetter81 H l)=0)
    (sameCentre : ∀ t : A, (∀ a, t*a=a*t) → ∀ j, χ j t=χ none t)
    (q : A→ₐ[K] Q) (free : q (H.E none)=0)
    (scalar : ∀ r, q (s r)=algebraMap K Q (res r)) :
    ∀ j r, χ j (s r)=res r := by
  obtain ⟨i,_,kill⟩ := originalNonzeroDeletedQuotientHasAnOriginalVertexCharacter81 H gen χ mark arrow q free
  intro j r
  have hq : q (s r-algebraMap K A (res r))=0 := by
    rw [map_sub,scalar,q.commutes,sub_self]
  have he : χ i (s r)=res r := by
    have h := kill _ hq
    rw [map_sub,(χ i).commutes,sub_eq_zero] at h
    exact h
  exact (sameCentre _ (central r) j).trans (((sameCentre _ (central r) i).symm).trans he)

#print axioms originalNonzeroDeletedQuotientHasAnOriginalVertexCharacter81
#print axioms originalAllCharacterScalarReadsFromActualNonzeroDeletedFibre81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending
end
