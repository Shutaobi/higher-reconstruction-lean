import HigherReconstruction.HHBarCharHExtPolarComparison

/-! The literal dg End of the primitive of the original normalized
Koszul factorization has the same residual model as the printed corner.
The primitive shift is treated by the existing modelPrimitive arrow,
not identified with the printed p₀ as a strict idempotent. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open PointRecovery.Morita (Zigzag)

universe u v w w'
variable {k : Type u} [Field k] [CharZero k]
  {I I' : Type v} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  (D : Data k I J) (E : Data k I' J')

abbrev literalPrimitiveDGEnd31 :=
  Characteristic.Upper.Endk (algebraMap k (DiagonalPowerBoxes.R k I))
    (D.blocks.primitive D.full_splits)

theorem recovered_from_literal_primitive_ends31
    (sq : D.o.isSome = true → ∃ a : k, a*a = -1)
    (sq' : E.o.isSome = true → ∃ a : k, a*a = -1)
    (z : Zigzag D.literalPrimitiveDGEnd31 E.literalPrimitiveDGEnd31) :
    D.Recovered E := by
  obtain ⟨rank,parity,hz⟩ := HExt.from_primitive D.layout E.layout
    sq sq' D.ad E.ad D.full_splits E.full_splits D.shape E.shape z
  exact ⟨rank,parity,D.reduced_split,D.reduced_deep,E.reduced_split,E.reduced_deep,hz⟩

#print axioms literalPrimitiveDGEnd31
#print axioms recovered_from_literal_primitive_ends31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
