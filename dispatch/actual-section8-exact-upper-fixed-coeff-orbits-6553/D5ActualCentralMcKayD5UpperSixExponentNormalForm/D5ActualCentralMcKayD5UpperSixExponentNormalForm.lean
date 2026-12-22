import D5ActualCentralMcKayD5UpperRotationSupport
import D5ActualCentralMcKayD5UpperReflectionSixPair

/-! Split a supported exponent on the actual ordered upper axes.
The diagonal has gap zero; each oriented off-diagonal orbit has its
unique positive step of six. This is a statement about indices only. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation

theorem originalD5UpperSixExponent_diagonal (e : Bool →₀ ℕ) (h : e false = e true) :
    e = originalD5UpperSixLeftExponent (e true) 0 := by
  apply Finsupp.ext
  intro j
  cases j
  · simpa [originalD5UpperSixLeftExponent] using h
  · simp [originalD5UpperSixLeftExponent]

theorem originalD5UpperSixExponent_left (e : Bool →₀ ℕ)
    (h : Nat.ModEq 6 (e false) (e true)) (hlt : e true < e false) :
    ∃! k : ℕ, 0 < k ∧ e = originalD5UpperSixLeftExponent (e true) k := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hlt.le).mp h.symm
  have hread : e false = e true + 6 * k := by omega
  refine ⟨k, ⟨by omega, ?_⟩, ?_⟩
  · apply Finsupp.ext
    intro j
    cases j
    · simpa [originalD5UpperSixLeftExponent] using hread
    · simp [originalD5UpperSixLeftExponent]
  · intro l hl
    have h₀ : e false = originalD5UpperSixLeftExponent (e true) l false :=
      congrArg (fun d : Bool →₀ ℕ => d false) hl.2
    have h₁ : e false = e true + 6 * l := by
      simpa [originalD5UpperSixLeftExponent] using h₀
    omega

theorem originalD5UpperSixExponent_right (e : Bool →₀ ℕ)
    (h : Nat.ModEq 6 (e false) (e true)) (hlt : e false < e true) :
    ∃! k : ℕ, 0 < k ∧ e = originalD5UpperSixRightExponent (e false) k := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hlt.le).mp h
  have hread : e true = e false + 6 * k := by omega
  refine ⟨k, ⟨by omega, ?_⟩, ?_⟩
  · apply Finsupp.ext
    intro j
    cases j
    · simp [originalD5UpperSixRightExponent]
    · simpa [originalD5UpperSixRightExponent] using hread
  · intro l hl
    have h₀ : e true = originalD5UpperSixRightExponent (e false) l true :=
      congrArg (fun d : Bool →₀ ℕ => d true) hl.2
    have h₁ : e true = e false + 6 * l := by
      simpa [originalD5UpperSixRightExponent] using h₀
    omega

theorem originalD5UpperSixExponent_normalForm (e : Bool →₀ ℕ)
    (h : Nat.ModEq 6 (e false) (e true)) :
    (e false = e true ∧ e = originalD5UpperSixLeftExponent (e true) 0) ∨
    (e true < e false ∧ ∃! k : ℕ, 0 < k ∧ e = originalD5UpperSixLeftExponent (e true) k) ∨
    (e false < e true ∧ ∃! k : ℕ, 0 < k ∧ e = originalD5UpperSixRightExponent (e false) k) := by
  rcases lt_trichotomy (e false) (e true) with hlt | he | hgt
  · exact Or.inr (Or.inr ⟨hlt, originalD5UpperSixExponent_right e h hlt⟩)
  · exact Or.inl ⟨he, originalD5UpperSixExponent_diagonal e he⟩
  · exact Or.inr (Or.inl ⟨hgt, originalD5UpperSixExponent_left e h hgt⟩)

#print axioms originalD5UpperSixExponent_diagonal
#print axioms originalD5UpperSixExponent_left
#print axioms originalD5UpperSixExponent_right
#print axioms originalD5UpperSixExponent_normalForm
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
