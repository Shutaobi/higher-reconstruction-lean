import D5ActualAffineCBHRepDeltaBlocks

/-! Six literal signed moment polynomials. The last two have an
incoming arrow and therefore a minus sign before subtracting λ.
Their support is the defining full δ vertex block. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open Edge
open DeltaMatrices (Mat E)

universe u
variable {R : Type u} [CommRing R]

def momentForm (x : Arrow → Mat R) : Option V → Mat R
  | none => x .out * x .back
  | some v =>
    ![x (.finite u₁) * x (.finite v₁),
      x (.finite u₂) * x (.finite v₂) - x (.finite v₁) * x (.finite u₁) - x .back * x .out,
      x (.finite Edge.plus) * x (.finite qplus) + x (.finite Edge.minus) * x (.finite qminus) -
        x (.finite v₂) * x (.finite u₂),
      -(x (.finite qplus) * x (.finite Edge.plus)),
      -(x (.finite qminus) * x (.finite Edge.minus))] v

theorem momentForm_block (x : Arrow → Mat R)
    (h : ∀ a, Block a.sourceVertex a.targetVertex (x a)) (v : Option V) :
    Block v v (momentForm x v) := by
  rcases v with _ | v
  · exact block_mul (h .out) (h .back)
  · fin_cases v
    · exact block_mul (h (.finite u₁)) (h (.finite v₁))
    · exact block_sub (block_sub (block_mul (h (.finite u₂)) (h (.finite v₂)))
        (block_mul (h (.finite v₁)) (h (.finite u₁)))) (block_mul (h .back) (h .out))
    · exact block_sub (block_add (block_mul (h (.finite Edge.plus)) (h (.finite qplus)))
        (block_mul (h (.finite Edge.minus)) (h (.finite qminus))))
        (block_mul (h (.finite v₂)) (h (.finite u₂)))
    · exact block_neg (block_mul (h (.finite qplus)) (h (.finite Edge.plus)))
    · exact block_neg (block_mul (h (.finite qminus)) (h (.finite Edge.minus)))

def rawMoment (lam : Option V → R) (v : Option V) : Mat (Polynomial R) :=
  momentForm (rawArrow R) v - (MvPolynomial.C (lam v) : Polynomial R) • E (Polynomial R) v

theorem rawMoment_block (lam : Option V → R) (v : Option V) : Block v v (rawMoment lam v) := by
  change Block v v
    (momentForm (rawArrow R) v - (MvPolynomial.C (lam v) : Polynomial R) • E (Polynomial R) v)
  exact block_sub
    (momentForm_block (rawArrow R) (fun a => ⟨rawArrow_source R a, rawArrow_target R a⟩) v)
    (block_smul (MvPolynomial.C (lam v) : Polynomial R) (block_E (R := Polynomial R) v))

#print axioms momentForm_block
#print axioms rawMoment_block
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
