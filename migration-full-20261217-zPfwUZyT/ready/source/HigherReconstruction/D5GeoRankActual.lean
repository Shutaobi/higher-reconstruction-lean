import HigherReconstruction.D5GeoRankSplit
import HigherReconstruction.D5GeoPointEquation

/-! Every formal split of the actual H_c is in the one-square branch.
The proof uses the explicit mod m³ calculation, not the dimension of
the hypersurface ring or a choice made by a splitting algorithm. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open ResidueDual.Node.Chart Moment.Transfer Characteristic.K.HExt.Polar
attribute [local instance] local_ring noeth four
variable {K : Type} [Field K] [CharZero K] (c : K)
set_option maxHeartbeats 2200000
set_option maxRecDepth 9600
set_option synthInstance.maxHeartbeats 230000

theorem rank_one {J : Type*} [Fintype J]
    (A : Split K Formal.V J) (E : S K ≃ₐ[K] S K) (move : E (H_c c) = A.potential) :
    IsEmpty J ∧ A.o.isSome = true ∧ Fintype.card A.residual = 3 := by
  obtain ⟨em,odd⟩ := RankOne.shape A
    (pow_le_pow_left' (ordinary_le K) 3 (QuotientLift.H_c_mod_three c)) E move
  letI := em
  have card : Fintype.card Formal.V = 4 := by decide
  exact ⟨em,odd,(RankOne.count A odd).trans (by rw [card])⟩

theorem odd_rank (M : Morse K) :
    let V := (germ c).split M
    IsEmpty ((germ c).pairIndex M) ∧ V.normalized.o.isSome = true ∧
      Fintype.card V.normalized.residual = 3 :=
  rank_one c ((germ c).split M) ((germ c).move M) ((germ c).moved M)

theorem arity_thirteen (M : Morse K) :
    3 * ((Fintype.card ((germ c).split M).normalized.residual : ℤ) + 1) < 13 := by
  rw [(odd_rank c M).2.2]
  decide

end First
end HigherReconstruction.D5Contact.Formal.Geometry
