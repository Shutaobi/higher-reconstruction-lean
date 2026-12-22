import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! Eliminate a negative lifted obstruction derivative on the same
native cochain by its own SDR projection. This is conditional on the
stated exact derivative read, not a proof that a particular defect
already satisfies that read. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)

theorem koszulQuarticCompletion_ofFlatDerivative31 (n : ℤ)
    (B : (SideData.KoszulC b).X (n+1)) (Y : J I ((n+1)+1) → k)
    (h : Square.diff b (into b false (n+1) B) =
      -(into b false ((n+1)+1) (A.s ((n+1)+1) Y))) :
    (SideData.KoszulC b).d (n+1) B = 0 ∧ Y = 0 ∧
      (SideData.KoszulC b).d n (-(A.t n B)) + B = A.s (n+1) (A.p (n+1) B) := by
  have hn : (SideData.KoszulC b).d (n+1) B = -(A.s ((n+1)+1) Y) := by
    apply into_inj b false ((n+1)+1)
    simpa only [into_diff,map_neg] using h
  have hp := congrArg (⇑(A.p ((n+1)+1))) hn
  rw [A.pd,map_neg,A.ps] at hp
  have hy : Y = 0 := by
    have q := congrArg (fun z : J I ((n+1)+1) → k => -z) hp
    simpa only [neg_zero,neg_neg] using q.symm
  have hc : (SideData.KoszulC b).d (n+1) B = 0 := by
    rw [hn,hy,map_zero,neg_zero]
  refine ⟨hc,hy,?_⟩
  have ht := A.deforms n B
  rw [hc,map_zero,add_zero] at ht
  simp only [map_neg,ht,neg_sub]
  abel

#print axioms koszulQuarticCompletion_ofFlatDerivative31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
