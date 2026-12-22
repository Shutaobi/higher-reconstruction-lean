import HigherReconstruction.DiagonalBRTVLiteralCokerDepthRealizedIso31
import HigherReconstruction.NQDepth

/-! The literal entry cokernel satisfies the requisite MCM-depth
alternative over its actual original quotient. Only depth of the
base itself is used; no ordinary localization equivalence is applied. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4700

open FiniteQuotient.Recognition.Periodic
variable [IsLocalRing R]

include a in
theorem literalEntryCokDepth31 (Q : Z2.Factor (P k I) F) (d : ℕ)
    (base : Depth.AtLeast R R d) :
    Subsingleton (s.entryCok Q).M ∨ Depth.AtLeast R (s.entryCok Q).M d := by
  letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
  let h := s.literalCokerDepthHyp31 a
  let V := Q.realize
  letI : Module R (Fold.cok V) := modR h V
  letI : Module.Finite R (Fold.cok V) := finR h V
  letI : IsScalarTower (P k I) R (Fold.cok V) :=
    IsScalarTower.of_algebraMap_smul
      (D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.act_eq h (Fold.killed V))
  let E : Fold.cok V ≃ₗ[R] (s.entryCok Q).M := s.literalCokerDepthRealizedIso31 a Q
  have ht : Subsingleton (Fold.cok V) ∨ Depth.AtLeast R (Fold.cok V) d :=
    (originalFrame h V).paired_cm base
  rcases ht with hz | ⟨ys,hlen,hmax,hreg⟩
  · exact Or.inl ⟨fun x y => E.symm.injective (hz.elim _ _)⟩
  · rcases subsingleton_or_nontrivial (s.entryCok Q).M with h0 | hn
    · exact Or.inl h0
    · letI := hn
      have hsplit : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext E.apply_symm_apply
      have weak := Depth.Trace.retract E.symm.toLinearMap E.toLinearMap hsplit ys hreg.1
      exact Or.inr ⟨ys,hlen,hmax,Depth.Trace.regular_of_weak hmax weak⟩

#print axioms literalEntryCokDepth31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
