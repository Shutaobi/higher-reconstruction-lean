import HigherReconstruction.MoserTangentSpan
import HigherReconstruction.MoserJetCyclicQuotient

/-! Augmented variations preserve the length filtration and therefore
descend to the existing finite jet quotient, with representatives
irrelevant in both the input word polynomial and the chosen direction. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit
open Finset Set

variable {k X : Type*} [Field k]

def long (k X : Type*) [Field k] (n : ℕ) : Submodule k (Poly k X) :=
  Finsupp.supported k k {w : List X | n ≤ w.length}

theorem long_iff (p : Poly k X) (n : ℕ) :
    p ∈ long k X n ↔ ∀ w : List X, w.length < n → p w = 0 := by
  rw [long, Finsupp.mem_supported']
  simp only [Set.mem_setOf_eq, not_le]

theorem long_span (n : ℕ) :
    long k X n = Submodule.span k ((word k) '' {w : List X | n ≤ w.length}) := by
  unfold long word
  exact Finsupp.supported_eq_span_single (R := k) _

theorem long_word {n : ℕ} (w : List X) (hw : n ≤ w.length) :
    word k w ∈ long k X n := by
  rw [long_span]
  exact Submodule.subset_span ⟨w,hw,rfl⟩

theorem long_mono {n m : ℕ} (h : n ≤ m) : long k X m ≤ long k X n := by
  intro p hp
  exact (long_iff p n).mpr fun w hw => (long_iff p m).mp hp w (hw.trans_le h)

theorem cat_long {n m : ℕ} {p q : Poly k X}
    (hp : p ∈ long k X n) (hq : q ∈ long k X m) :
    cat k X p q ∈ long k X (n+m) := by
  rw [long_span] at hp
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨u,hu,rfl⟩ := h
    rw [long_span] at hq
    induction hq using Submodule.span_induction with
    | mem q h =>
      obtain ⟨v,hv,rfl⟩ := h
      rw [cat_word]
      exact long_word _ (by simpa only [List.length_append] using Nat.add_le_add hu hv)
    | zero => simp
    | add p q _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | smul a p _ hp => rw [map_smul]; exact Submodule.smul_mem _ _ hp
  | zero => simp
  | add p q _ _ hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hp hq
  | smul a p _ hp =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hp

theorem augmented_long (D : augmented k X) : D.val ∈ long k X 1 := by
  apply (long_iff _ _).mpr
  intro w hw
  cases w with
  | nil => exact D.property
  | cons x w => simp at hw

theorem variationWord_long (D : X → augmented k X) (u : List X) :
    variationWord (fun i => (D i).val) u ∈ long k X u.length := by
  induction u with
  | nil => exact Submodule.zero_mem _
  | cons a u ih =>
    rw [variationWord]
    apply Submodule.add_mem
    · simpa only [List.length_cons, Nat.add_comm] using
        cat_long (augmented_long (D a)) (long_word u (le_refl _))
    · simpa only [List.length_cons, Nat.add_comm] using
        cat_long (long_word [a] (by simp : 1 ≤ [a].length)) ih

theorem variation_long (D : X → augmented k X) {p : Poly k X} {n : ℕ}
    (hp : p ∈ long k X n) : variation (fun i => (D i).val) p ∈ long k X n := by
  rw [long_span] at hp
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨u,hu,rfl⟩ := h
    rw [variation_word]
    exact long_mono hu (variationWord_long D u)
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | smul a p _ hp => rw [map_smul]; exact Submodule.smul_mem _ _ hp

theorem polyJet_sub_long {n : ℕ} {p q : Poly k X} :
    polyJet n p = polyJet n q ↔ p-q ∈ long k X n := by
  rw [polyJet_eq_iff, long_iff]
  simp only [Finsupp.sub_apply, sub_eq_zero]

theorem jetVariation_input_independent (D : X → augmented k X)
    {n : ℕ} {p q : Poly k X} (h : polyJet n p = polyJet n q) :
    polyJet n (variation (fun i => (D i).val) p) =
      polyJet n (variation (fun i => (D i).val) q) := by
  rw [polyJet_sub_long, ← map_sub]
  exact variation_long D (polyJet_sub_long.mp h)

theorem variationWord_target_long (D E : X → Poly k X) {n : ℕ}
    (h : ∀ i, D i - E i ∈ long k X n) (u : List X) :
    variationWord D u - variationWord E u ∈ long k X n := by
  induction u with
  | nil => simp [variationWord]
  | cons a u ih =>
    rw [variationWord, variationWord, add_sub_add_comm]
    apply Submodule.add_mem
    · rw [← LinearMap.sub_apply, ← map_sub]
      simpa only [Nat.add_zero] using cat_long (h a) (long_word u (Nat.zero_le _))
    · rw [← map_sub]
      simpa only [Nat.zero_add] using cat_long (long_word [a] (Nat.zero_le _)) ih

theorem variation_target_long (D E : X → Poly k X) {n : ℕ}
    (h : ∀ i, D i - E i ∈ long k X n) (p : Poly k X) :
    variation D p - variation E p ∈ long k X n := by
  change (variation D - variation E) p ∈ long k X n
  induction p using word_ind with
  | one u => simpa only [LinearMap.sub_apply, variation_word] using variationWord_target_long D E h u
  | zero => simp
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | smul a p hp => rw [map_smul]; exact Submodule.smul_mem _ _ hp

theorem jetVariation_direction_independent (D E : X → Poly k X) {n : ℕ}
    (h : ∀ i, polyJet n (D i) = polyJet n (E i)) (p : Poly k X) :
    polyJet n (variation D p) = polyJet n (variation E p) :=
  polyJet_sub_long.mpr (variation_target_long D E (fun i => polyJet_sub_long.mp (h i)) p)

def polyCycJet (k X : Type*) [Field k] (n : ℕ) : Cyc k X →ₗ[k] CyclicJet k X n :=
  (comm k X).liftQ ((cyclicProj k X n).comp (polyJetLin k X n)) (by
    intro p h
    change cyclicProj k X n (polyJetLin k X n p) = 0
    rw [cyclicProj, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (polyComms_project h))

@[simp] theorem polyCycJet_trace (n : ℕ) (p : Poly k X) :
    polyCycJet k X n (trace k X p) = cyclicProj k X n (polyJet n p) := rfl

variable [Fintype X] [DecidableEq X]

/-- The exact range of the augmented word variation projected to the
paper's actual finite cyclic word quotient. -/
theorem tangent_jet_range (n : ℕ) (p : Poly k X) :
    LinearMap.range ((polyCycJet k X n).comp (tangent p)) =
      Submodule.map (polyCycJet k X n) (Submodule.span k (cyclicSandwich p)) := by
  rw [LinearMap.range_comp, tangent_eq_sandwich]

#print axioms jetVariation_input_independent
#print axioms jetVariation_direction_independent
#print axioms polyCycJet_trace
#print axioms tangent_jet_range

end HigherReconstruction.Moser.InverseLimit
