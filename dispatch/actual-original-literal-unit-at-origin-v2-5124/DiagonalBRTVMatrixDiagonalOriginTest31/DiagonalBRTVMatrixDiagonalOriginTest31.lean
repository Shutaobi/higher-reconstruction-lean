import HigherReconstruction.DiagonalBRTVEntryFormula

/-! The tested diagonal of a degree-minus-one boundary is zero after
a coefficient ring homomorphism killing the actual differential
entries. Kept independent of the literal cycle quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u v w
variable {A : Type u} {K : Type v} {J : Type w}
  [CommRing A] [CommRing K] [Fintype J]

theorem matrixDiagonal_addBoundary_readZero31 (ρ : A →+* K)
    (D W : Matrix J J A) (hD : ∀ i j, ρ (D i j) = 0) (i : J) :
    ρ ((D * W + W * D) i i) = 0 := by
  have hl : ρ ((D * W) i i) = 0 := by
    rw [Matrix.mul_apply,map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul,hD,zero_mul]
  have hr : ρ ((W * D) i i) = 0 := by
    rw [Matrix.mul_apply,map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul,hD,mul_zero]
  rw [Matrix.add_apply,map_add,hl,hr,zero_add]

#print axioms matrixDiagonal_addBoundary_readZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
