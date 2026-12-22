import HigherReconstruction.DiagonalBRTVActualKoszulAttachmentCone31
import HigherReconstruction.DiagonalBRTVActualKoszulAttachmentReduction31

/-! One true finite replacement step: choose all cycles in the
next row of the *same* mapping cone, attach their actual free
cell, and enlarge the cohomologically correct range by one row.
The canonical reduction Cover is preserved. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable [IsDomain (P k I)] [IsNoetherianRing (P k I)]
variable {A B : KoszulBounded31 F}

theorem nativeKoszulFiniteApproxStep31 (hF : F ≠ 0) (f : A ⟶ B) (n : ℤ)
    (hCover : Cover (nativeKoszulReductionProjectionP31 A))
    (hHigh : ∀ j : ℤ, n < j → NativeKoszulCohZeroAt31 (nativeKoszulCone31 f) j) :
    ∃ A' : KoszulBounded31 F, ∃ g : A' ⟶ B,
      Cover (nativeKoszulReductionProjectionP31 A') ∧
      ∀ j : ℤ, n ≤ j → NativeKoszulCohZeroAt31 (nativeKoszulCone31 g) j := by
  obtain ⟨r,b,hb⟩ := nativeKoszulCellCycleCover31 (nativeKoszulCone31 f) (n+1)
  let g := nativeKoszulAttAug31 b
  refine ⟨nativeKoszulAtt31 b,g,
    nativeKoszulReductionAttCover31 b hCover (nativeKoszulCell_reductionCover31 hF (n+1) r),?_⟩
  intro j hj
  have hc : NativeKoszulCohZeroAt31 (nativeKoszulCell31 (F:=F) (n+1) r) (j+1) :=
    nativeKoszulCell_cohZeroAway31 hF (n+1) r (j+1) (by omega)
  apply nativeKoszulAttCone_cohZero31 b j
  by_cases h : j=n
  · subst j
    exact nativeKoszulCone_cohZero_kill31 b n hc hb
  · exact nativeKoszulCone_cohZero_succ31 b j hc (hHigh j (by omega))

#print axioms nativeKoszulFiniteApproxStep31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
