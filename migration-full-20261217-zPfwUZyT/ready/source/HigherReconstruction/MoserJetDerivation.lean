import HigherReconstruction.MoserJetLeibniz

/-!
# All augmented derivations of the actual finite word algebra

No dimension formula for the Lie algebra is assumed. A derivation is
determined by its values on the letters, and any jet with vanishing
constant coefficient is allowed as an assigned value. This includes
degenerate cuts where a letter vanishes.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k] {n : ℕ}

structure AugJetDerivation (k X : Type*) [Field k] (n : ℕ) where
  toLin : JetVec k X n →ₗ[k] JetVec k X n
  leibniz : ∀ a b, toLin (jProduct a b) =
    jProduct (toLin a) b + jProduct a (toLin b)
  letter_aug : ∀ x : X, flatten (toLin (polyJetLin k X n (word k [x]))) [] = 0

theorem jetD_letter (D : X → augmented k X) (x : X) :
    jetDLinear (n := n) D (polyJetLin k X n (word k [x])) =
      polyJetLin k X n (D x).val := by
  change jetD D (polyJet n (word k [x])) = polyJet n (D x).val
  rw [jetD_poly, variation_word, variationWord, variationWord, cat_empty_right, map_zero, add_zero]

def AugJetDerivation.direction (D : AugJetDerivation k X n) (x : X) : augmented k X :=
  ⟨flatten (D.toLin (polyJetLin k X n (word k [x]))), D.letter_aug x⟩

set_option maxHeartbeats 800000 in
theorem direction_letter (D : AugJetDerivation k X n) (x : X) :
    jetDLinear D.direction (polyJetLin k X n (word k [x])) =
      D.toLin (polyJetLin k X n (word k [x])) := by
  rw [jetD_letter]
  exact polyJet_flat _

theorem derivation_unit_zero (D : AugJetDerivation k X n) :
    D.toLin (polyJetLin k X n (word k [])) = 0 := by
  let e : JetVec k X n := trunc n fUnit
  have eu : polyJetLin k X n (word k []) = e := polyJet_one n
  have he (Q : JetVec k X n) : jProduct e Q = Q := j_one_mul Q
  have eh (Q : JetVec k X n) : jProduct Q e = Q := j_mul_one Q
  have h := D.leibniz e e
  rw [he, eh, he] at h
  rw [eu]
  have ee : D.toLin e + 0 = D.toLin e + D.toLin e := (add_zero _).trans h
  exact (add_left_cancel ee).symm

theorem derivation_word (D : AugJetDerivation k X n) (w : List X) :
    jetDLinear D.direction (polyJetLin k X n (word k w)) =
      D.toLin (polyJetLin k X n (word k w)) := by
  induction w with
  | nil =>
      rw [derivation_unit_zero]
      change jetD D.direction (polyJet n (word k [])) = 0
      rw [jetD_poly, variation_word, variationWord]
      exact map_zero (polyJetLin k X n)
  | cons x w ih =>
      have e : polyJetLin k X n (word k (x::w)) =
          jProduct (polyJetLin k X n (word k [x])) (polyJetLin k X n (word k w)) := by
        change polyJet n (word k (x::w)) = jMul (polyJet n (word k [x])) (polyJet n (word k w))
        rw [← polyJet_cat, cat_word]
        rfl
      rw [e, D.leibniz]
      change jetD D.direction
          (jProduct (polyJetLin k X n (word k [x])) (polyJetLin k X n (word k w))) = _
      rw [jetD_leibniz]
      change jProduct (jetDLinear D.direction (polyJetLin k X n (word k [x])))
          (polyJetLin k X n (word k w)) +
        jProduct (polyJetLin k X n (word k [x]))
          (jetDLinear D.direction (polyJetLin k X n (word k w))) = _
      rw [direction_letter, ih]

theorem derivation_by_letters (D : AugJetDerivation k X n) :
    jetDLinear D.direction = D.toLin := by
  have h (p : Poly k X) :
      jetDLinear D.direction (polyJetLin k X n p) = D.toLin (polyJetLin k X n p) := by
    induction p using word_ind with
    | one w => exact derivation_word D w
    | zero => rw [map_zero (polyJetLin k X n), map_zero, map_zero]
    | add p q hp hq => rw [map_add (polyJetLin k X n), map_add, map_add, hp, hq]
    | smul a p hp => rw [map_smul (polyJetLin k X n), map_smul, map_smul, hp]
  apply LinearMap.ext
  intro P
  obtain ⟨p,hp⟩ := polyJet_surj n P
  change polyJetLin k X n p = P at hp
  rw [← hp]
  exact h p

theorem jetD_aug (A : X → augmented k X) (x : X) :
    flatten (jetDLinear (n := n) A (polyJetLin k X n (word k [x]))) [] = 0 := by
  rw [jetD_letter]
  by_cases hn : 0 < n
  · have h := (polyJet_eq_iff n).mp (polyJet_flat (polyJet n (A x).val)) [] (by simpa using hn)
    exact h.trans (A x).property
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp [flatten]

def fromDirection (A : X → augmented k X) : AugJetDerivation k X n where
  toLin := jetDLinear A
  leibniz := jetD_leibniz A
  letter_aug := jetD_aug A

/-- At the actual finite cyclic quotient, evaluation of *all* augmented
derivations gives exactly the image of the polynomial cyclic ideal span.
The potential representative may be replaced by any polynomial with
the same jet, by jetVariation_input_independent. -/
theorem actual_tangent_jet [Fintype X] [DecidableEq X] (p : Poly k X) :
    Set.range (fun D : AugJetDerivation k X n =>
      cyclicProj k X n (D.toLin (polyJetLin k X n p))) =
    ↑(Submodule.map (polyCycJet k X n) (Submodule.span k (cyclicSandwich p))) := by
  ext z
  rw [← tangent_jet_range n p]
  constructor
  · rintro ⟨D,rfl⟩
    refine ⟨D.direction, ?_⟩
    change polyCycJet k X n (tangent p D.direction) =
      cyclicProj k X n (D.toLin (polyJetLin k X n p))
    rw [← derivation_by_letters D]
    change polyCycJet k X n (tangent p D.direction) =
      cyclicProj k X n (jetD D.direction (polyJet n p))
    rw [tangent_value, jetD_poly, polyCycJet_trace]
  · rintro ⟨D,rfl⟩
    refine ⟨fromDirection D, ?_⟩
    change cyclicProj k X n (jetD D (polyJet n p)) = polyCycJet k X n (tangent p D)
    rw [tangent_value, jetD_poly, polyCycJet_trace]

#print axioms derivation_by_letters
#print axioms fromDirection
#print axioms actual_tangent_jet

end HigherReconstruction.Moser.InverseLimit
