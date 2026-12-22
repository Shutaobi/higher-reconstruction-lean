import HigherReconstruction.DiagonalBRTVLiteralRealizedCokerOverP31
import HigherReconstruction.DiagonalBRTVEntryCok
import HigherReconstruction.KICoker

/-! Both presentations descend via the very same quotient π and
the same original R-action on the literal coker. Keep this identity
before applying the periodic module's depth theorem. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4700

abbrev literalCokerDepthHyp31 :
    letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
    FiniteQuotient.Recognition.Periodic.Hyp (P k I) R := by
  letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
  exact {
    w := F
    reg := a.nonzerodivisor
    onto := s.onto
    zero := by
      intro x
      change s.π x = 0 ↔ ∃ y, F*y=x
      rw [s.eq_zero, Ideal.mem_span_singleton]
      exact ⟨fun ⟨y,h⟩ => ⟨y,h.symm⟩, fun ⟨y,h⟩ => ⟨y,h.symm⟩⟩ }

def literalCokerDepthRealizedIso31 (Q : Z2.Factor (P k I) F) :
    letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
    letI : Module R (Fold.cok Q.realize) := modR (s.literalCokerDepthHyp31 a) Q.realize
    Fold.cok Q.realize ≃ₗ[R] (s.entryCok Q).M := by
  letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
  let C := s.entryCok Q
  letI : Module (P k I) C.M := Module.compHom C.M s.π.toRingHom
  letI : IsScalarTower (P k I) R C.M :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let E := Z2.literalRealizedCokerOverP31 Q
  let G : Fold.cok Q.realize ≃ₗ[P k I] C.M := {
    E.toAddEquiv with
    map_smul' := by
      intro z x
      change E (z • x) = s.act (s.π z) (E x)
      rw [s.act_eq Q.killed]
      exact E.map_smul z x }
  exact descendEquiv (s.literalCokerDepthHyp31 a) Q.realize G

#print axioms literalCokerDepthHyp31
#print axioms literalCokerDepthRealizedIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
