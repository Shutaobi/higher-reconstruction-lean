import HigherReconstruction.DiagonalBRTVAmbientProjectivePresentationLiteralCoker31
import HigherReconstruction.DiagonalBRTVEntryCok

/-! The finite ambient presentation, when it is a presentation of the
specified actual coherent R-module, realizes that very module as the
specified literal entry cokernel. Descent uses the same π and its
surjectivity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxHeartbeats 850000
set_option maxRecDepth 4400

abbrev AmbientPresentationOfCoh31 (C : Coh R) :=
  letI : Module (P k I) C.M := Module.compHom C.M s.π.toRingHom
  Z2.AmbientProjectivePresentation31 (P k I) F C.M

theorem actualEntryCokOfAmbientPresentation31 (C : Coh R) (T : s.AmbientPresentationOfCoh31 C) :
    ∃ Q : Z2.Label F, Nonempty ((s.entryCok Q.down).M ≃ₗ[R] C.M) := by
  letI : Module (P k I) C.M := Module.compHom C.M s.π.toRingHom
  let T' : Z2.AmbientProjectivePresentation31 (P k I) F C.M := T
  obtain ⟨Q,⟨e⟩⟩ := T'.representedNativeLiteralCoker31
  let h : (s.entryCok Q.down).M →ₗ[R] C.M := {
    toFun := e
    map_add' := e.map_add
    map_smul' := by
      intro r x
      obtain ⟨q,rfl⟩ := s.onto r
      change e (s.act (s.π q) x) = q • e x
      rw [s.act_eq Q.down.killed]
      exact e.map_smul q x }
  exact ⟨Q,⟨LinearEquiv.ofBijective h e.bijective⟩⟩

#print axioms actualEntryCokOfAmbientPresentation31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
