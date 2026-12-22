import HigherReconstruction.DiagonalBRTVLiteralSignedShiftExtendsScalar21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftShortExactFreeR21
import HigherReconstruction.FASequence

/-! From the actual original signed suspension row, compare to a
second finite-projective inclusion j' of its very same source,
without replacing either suspension quotient. Only a forward
comparison is constructed here. Stable invertibility of that
comparison for an arbitrary geometric suspension requires the
reverse extension across j', not across the original j_Q. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalSignedShiftSlice21 (aAff : Affine F) :
    Slice R (s.entryCok Q.down).M (s.literalShiftFreeCoh31 Q.down).M
      (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M where
  i := literalShiftInclR31 s Q.down
  p := literalSignedShiftQuotientR21 s Q.down
  inj := literalSignedShiftInclR_injective_of_affine21 s Q.down aAff
  onto := literalSignedShiftQuotientR_surjective21 s Q.down
  exactness := literalSignedShiftQuotientR_eqZero21 s Q.down

theorem literalSignedShift_extendsProjective21 (aAff : Affine F)
    {J' : Type u} [AddCommGroup J'] [Module R J'] [Module.Projective R J'] [Module.Finite R J']
    (j' : (s.entryCok Q.down).M →ₗ[R] J') :
    ∃ u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J',
      ∀ x, u₀ (literalShiftInclR31 s Q.down x) = j' x := by
  let row := literalSignedShiftSlice21 s Q aAff
  have h : row.Extends R := by
    intro v
    obtain ⟨d,hd⟩ := literalSignedShift_extendsScalar21 s Q aAff.nonzerodivisor v
    exact ⟨d,LinearMap.congr_fun hd⟩
  exact row.proj (X:=J') h j'

theorem literalSignedShift_compareQuotient21 (aAff : Affine F)
    {J' S' : Type u} [AddCommGroup J'] [Module R J'] [Module.Projective R J'] [Module.Finite R J']
    [AddCommGroup S'] [Module R S']
    (j' : (s.entryCok Q.down).M →ₗ[R] J') (q' : J' →ₗ[R] S')
    (hz : ∀ x, q' (j' x) = 0) :
    ∃ (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J')
      (α : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] S'),
      (∀ x, u₀ (literalShiftInclR31 s Q.down x) = j' x) ∧
      (∀ z, α (literalSignedShiftQuotientR21 s Q.down z) = q' (u₀ z)) := by
  obtain ⟨u₀,hu⟩ := literalSignedShift_extendsProjective21 s Q aAff j'
  let row := literalSignedShiftSlice21 s Q aAff
  have h : ∀ x, (q'.comp u₀) (row.i x) = 0 := fun x =>
    (congrArg (fun z : J' => q' z) (hu x)).trans (hz x)
  obtain ⟨α,hα⟩ := row.descend (q'.comp u₀) h
  exact ⟨u₀,α,hu,hα⟩

#print axioms literalSignedShiftSlice21
#print axioms literalSignedShift_extendsProjective21
#print axioms literalSignedShift_compareQuotient21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
