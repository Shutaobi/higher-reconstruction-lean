import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21

/-! With the same specified pair u/v, retain a representative
read of each descended middle defect. These are the actual
t q = v u − 1 and t' q' = u v − 1, before taking stable classes
or comparing any third-point composite. -/
noncomputable section
universe u
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice

variable {R A J J' S S' : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup J] [Module R J]
  [AddCommGroup J'] [Module R J'] [AddCommGroup S] [Module R S]
  [AddCommGroup S'] [Module R S']

theorem middleDefect_quotientRepresentative21
    (src : Slice R A J S) (dst : Slice R A J' S')
    (u₀ : J →ₗ[R] J') (v₀ : J' →ₗ[R] J)
    (hu : ∀ x, u₀ (src.i x) = dst.i x) (hv : ∀ x, v₀ (dst.i x) = src.i x) :
    ∃! t : S →ₗ[R] J, ∀ z, t (src.p z) = v₀ (u₀ z) - z := by
  let defect : J →ₗ[R] J := v₀.comp u₀ - LinearMap.id
  have hz (x : A) : defect (src.i x) = 0 := by
    change v₀ (u₀ (src.i x)) - src.i x = 0
    rw [hu x,hv x,sub_self]
  obtain ⟨t,ht⟩ := src.descend defect hz
  refine ⟨t,ht,?_⟩
  intro t₀ h₀
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := src.onto x
  exact (h₀ z).trans (ht z).symm

#print axioms middleDefect_quotientRepresentative21
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic

variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSignedShift_fixedMiddleRepresentatives21
    (aAff : Affine F) (J' S' : Coh R)
    (other : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (u₀ : (s.literalShiftFreeCoh31 Q.down).M →ₗ[R] J'.M)
    (v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M)
    (hu : ∀ x, u₀ (literalShiftInclR31 s Q.down x) = other.i x)
    (hv : ∀ x, v₀ (other.i x) = literalShiftInclR31 s Q.down x) :
    ∃ (t : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R]
          (s.literalShiftFreeCoh31 Q.down).M)
      (t' : S'.M →ₗ[R] J'.M),
      (∀ z, t (literalSignedShiftQuotientR21 s Q.down z) = v₀ (u₀ z) - z) ∧
      (∀ z, t' (other.p z) = u₀ (v₀ z) - z) := by
  let src := literalSignedShiftSlice21 s Q aAff
  obtain ⟨t,ht,_⟩ := Slice.middleDefect_quotientRepresentative21 src other u₀ v₀ hu hv
  obtain ⟨t',ht',_⟩ := Slice.middleDefect_quotientRepresentative21 other src v₀ u₀ hv hu
  exact ⟨t,t',ht,ht'⟩

#print axioms literalSignedShift_fixedMiddleRepresentatives21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
