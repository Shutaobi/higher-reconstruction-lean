import HigherReconstruction.ContactCliffordSigns

/-! One checked homogeneous component of Laurent-polydifferential
insertion. The inserted cochain may have nonzero internal degree.
The original exterior map is linear in the chosen slot; the scalar
polynomial factors and all Koszul signs move through this actual map. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Clifford

variable {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]

theorem insertion_term (left block right : List Letter) (a c δ : ℤ)
    (hδ : Even (δ-a)) (outer : U →ₗ[k] V) (inner : U)
    (outerPolynomial innerPolynomial : k) :
    ((-1 : k) ^ (crosses (left ++ collapsed block a c :: right) +
      δ*(extDegree left+exponent left))) •
      (outerPolynomial • outer (((-1 : k) ^ crosses block) • (innerPolynomial • inner))) =
    ((-1 : k) ^ (crosses (left ++ block ++ right) + δ*extDegree left)) •
      ((outerPolynomial*innerPolynomial) • outer inner) := by
  simp only [map_smul, smul_smul]
  have s := insertion_sign k left block right a c δ hδ
  have s' : (-1:k) ^ (crosses (left ++ collapsed block a c :: right) +
      δ*(extDegree left+exponent left)) * (-1:k) ^ crosses block =
      (-1:k) ^ (crosses (left ++ block ++ right) + δ*extDegree left) := by
    rw [← zpow_add₀ (by norm_num : (-1:k) ≠ 0)]
    rw [add_comm _ (crosses block)]
    simpa only [add_assoc] using s
  have e :
      (-1:k) ^ (crosses (left ++ collapsed block a c :: right) +
        δ*(extDegree left+exponent left)) *
        (outerPolynomial * ((-1:k) ^ crosses block * innerPolynomial)) =
      ((-1:k) ^ (crosses (left ++ collapsed block a c :: right) +
        δ*(extDegree left+exponent left)) * (-1:k) ^ crosses block) *
        (outerPolynomial*innerPolynomial) := by ring
  rw [e,s']

def halfWords [CharZero k] (x : List Letter) : List k :=
  x.map (fun z => (z.2 : k) / 2)

theorem halfWords_collapse [CharZero k] (left block right : List Letter) (a c : ℤ) :
    halfWords (k:=k) (left ++ collapsed block a c :: right) =
      halfWords (k:=k) left ++ ((exponent block : k) / 2 + (c : k)) :: halfWords (k:=k) right := by
  simp [halfWords,half_exponent_block]

#print axioms insertion_term
#print axioms halfWords_collapse
end HigherReconstruction.ContactFormal.Clifford
