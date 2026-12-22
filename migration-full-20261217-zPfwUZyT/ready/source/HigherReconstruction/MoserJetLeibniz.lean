import HigherReconstruction.MoserJetVariation

/-! Actual Leibniz proof on signed-free polynomial words, then on the
paper's finite augmented word quotient. -/

noncomputable section
namespace HigherReconstruction.Moser

variable {k X : Type*} [Field k]

theorem variationWord_append (D : X → Poly k X) (u v : List X) :
    variationWord D (u ++ v) =
      cat k X (variationWord D u) (word k v) +
      cat k X (word k u) (variationWord D v) := by
  induction u with
  | nil => simp [variationWord, cat_empty_left]
  | cons a u ih =>
    simp only [List.cons_append, variationWord, ih]
    rw [map_add (cat k X), LinearMap.add_apply, map_add (cat k X (word k [a]))]
    rw [cat_assoc (D a) (word k u), cat_word u v]
    rw [cat_assoc (word k [a]) (variationWord D u)]
    have hword : cat k X (word k [a]) (word k u) = word k (a::u) := cat_word [a] u
    rw [← cat_assoc (word k [a]) (word k u), hword]
    exact (add_assoc _ _ _).symm

theorem variation_cat (D : X → Poly k X) (p q : Poly k X) :
    variation D (cat k X p q) =
      cat k X (variation D p) q + cat k X p (variation D q) := by
  induction p using word_ind with
  | one u =>
    induction q using word_ind with
    | one v =>
      rw [cat_word, variation_word, variationWord_append, variation_word, variation_word]
    | zero => simp
    | add p q hp hq =>
      rw [map_add (cat k X (word k u)), map_add (variation D), hp, hq,
        map_add (cat k X (variation D (word k u))), map_add (variation D),
        map_add (cat k X (word k u))]
      exact add_add_add_comm _ _ _ _
    | smul a p hp =>
      rw [map_smul (cat k X (word k u)), map_smul (variation D), hp,
        map_smul (cat k X (variation D (word k u))), map_smul (variation D),
        map_smul (cat k X (word k u)), smul_add]
  | zero => simp
  | add p r hp hr =>
    rw [map_add (cat k X), LinearMap.add_apply, map_add (variation D), hp, hr,
      map_add (variation D)]
    simp only [map_add, LinearMap.add_apply]
    exact add_add_add_comm _ _ _ _
  | smul a p hp =>
    rw [map_smul (cat k X), LinearMap.smul_apply, map_smul (variation D), hp,
      map_smul (variation D)]
    simp only [map_smul, LinearMap.smul_apply, smul_add]

namespace InverseLimit
variable {n : ℕ}

def jetD (D : X → augmented k X) (P : JetVec k X n) : JetVec k X n :=
  polyJet n (variation (fun i => (D i).val) (flatten P))

theorem jetD_poly (D : X → augmented k X) (p : Poly k X) :
    jetD D (polyJet n p) = polyJet n (variation (fun i => (D i).val) p) :=
  jetVariation_input_independent D (polyJet_flat _)

theorem jetD_leibniz (D : X → augmented k X) (P Q : JetVec k X n) :
    jetD D (jProduct P Q) = jProduct (jetD D P) Q + jProduct P (jetD D Q) := by
  obtain ⟨p,rfl⟩ := polyJet_surj n P
  obtain ⟨q,rfl⟩ := polyJet_surj n Q
  change jetD D (jMul (polyJet n p) (polyJet n q)) =
    jAdd (jMul (jetD D (polyJet n p)) (polyJet n q))
      (jMul (polyJet n p) (jetD D (polyJet n q)))
  rw [← polyJet_cat, jetD_poly, jetD_poly, jetD_poly, variation_cat]
  rw [polyJet_add, polyJet_cat, polyJet_cat]

theorem jetD_add (D : X → augmented k X) (P Q : JetVec k X n) :
    jetD D (P+Q) = jetD D P + jetD D Q := by
  obtain ⟨p,rfl⟩ := polyJet_surj n P
  obtain ⟨q,rfl⟩ := polyJet_surj n Q
  change jetD D (jAdd (polyJet n p) (polyJet n q)) =
    jAdd (jetD D (polyJet n p)) (jetD D (polyJet n q))
  rw [← polyJet_add, jetD_poly, jetD_poly, jetD_poly, map_add, polyJet_add]

theorem jetD_smul (D : X → augmented k X) (c : k) (P : JetVec k X n) :
    jetD D (c • P) = c • jetD D P := by
  obtain ⟨p,rfl⟩ := polyJet_surj n P
  change jetD D (jScale c (polyJet n p)) = jScale c (jetD D (polyJet n p))
  rw [← polyJet_smul, jetD_poly, jetD_poly, map_smul, polyJet_smul]

def jetDLinear (D : X → augmented k X) : JetVec k X n →ₗ[k] JetVec k X n where
  toFun := jetD D
  map_add' := jetD_add D
  map_smul' := jetD_smul D

#print axioms variation_cat
#print axioms jetD_leibniz
#print axioms jetDLinear
end InverseLimit
end HigherReconstruction.Moser
