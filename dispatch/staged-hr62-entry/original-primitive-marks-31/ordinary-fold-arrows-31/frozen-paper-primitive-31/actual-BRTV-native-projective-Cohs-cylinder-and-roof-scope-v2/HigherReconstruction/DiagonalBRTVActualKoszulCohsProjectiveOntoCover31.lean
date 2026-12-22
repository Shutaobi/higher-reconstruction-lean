import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveCylinder31
import HigherReconstruction.DiagonalBRTVActualBRTVCohsProjectiveCover31
import HigherReconstruction.DiagonalBRTVActualBoundedKoszulDiskAcyclic31
import HigherReconstruction.DiagonalBRTVActualKoszulSurjReplacement31

/-! Add the previously verified *acyclic* projective disk of the
target to the true 4032 projective quasi cover. This supplies actual
termwise onto projective covers of all bounded finite strict objects. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
open DiagonalTower (Quasi)
universe u
variable {k I : Type u} [Field k] {F : P k I}

variable [Fintype I]

theorem actualKoszulCohsProjectiveOntoCover31 (a : Affine F) (A : KoszulBounded31 F) :
    ∃ T : actualKoszulFiniteProjectiveObj31 F, ∃ p : T.val ⟶ A,
      quasi31 F p ∧ ∀ i, Function.Surjective (p.val.app i) := by
  obtain ⟨U,hU,s,hs⟩ := actualBRTVCohsProjectiveCover31 a A
  let W := actualBoundedKoszulDisk31 A
  let b := actualBoundedKoszulDiskProj31 A
  let T : actualKoszulFiniteProjectiveObj31 F :=
    ⟨nativeKoszulProd31 U W,nativeKoszulProd_projectiveTerms31 hU (actualBoundedKoszulDiskProjective31 A)⟩
  exact ⟨T,nativeKoszulSurjReplacement31 s b,
    nativeKoszulSurjReplacement_quasi31 s b hs (actualBoundedKoszulDisk_acyclic31 A),
    nativeKoszulSurjReplacement_onto31 s b (actualBoundedKoszulDiskProj_onto31 A)⟩

#print axioms actualKoszulCohsProjectiveOntoCover31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
