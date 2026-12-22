import HigherReconstruction.DiagonalBRTVFoldEntryClosedSurjective31
import HigherReconstruction.DiagonalBRTVFoldEntryCokerNaturality31
import HigherReconstruction.DiagonalBRTVActualCokerArrowDecomposition31

/-! Every actual Fold-cokernel arrow lifts to a closed raw morphism.
Transport through the fixed coordinate charts, lift the same literal
map and pull back along the genuine strict entry embedding, then use
the checked ordinary square to recover exactly the original f. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
open PointRecovery PointRecovery.Morita Characteristic.Upper
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {X Y : Probe (P k I) (curvature F)}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem actualFoldCokerArrowLift31 (a : Affine F) (f : (s.cokernel X).M →ₗ[R] (s.cokernel Y).M) :
    ∃ g : Ar X Y 0, ∃ hg : (H X Y).d 0 g = 0, s.foldClosedCokerMap31 g hg = f := by
  let f' := (s.isoCok Y).toLinearMap.comp (f.comp (s.isoCok X).symm.toLinearMap)
  let x := s.literalActualCokerArrowLift31 (Q:=ULift.up (Z2.fold X)) (T:=ULift.up (Z2.fold Y)) a f'
  have hx : s.onLiteralClosedCoker31 x = f' :=
    s.literalActualCokerArrowLift31_coker a f'
  obtain ⟨g,hg,hgx⟩ := foldEntryClosed31_surj x
  have he : s.onLiteralClosedCoker31 (foldEntryClosed31 g hg) = f' :=
    (congrArg (s.onLiteralClosedCoker31 (Q:=ULift.up (Z2.fold X)) (T:=ULift.up (Z2.fold Y))) hgx).trans hx
  have h := s.foldEntryCoker_naturality31 g hg
  rw [he] at h
  refine ⟨g,hg,LinearMap.ext fun z => (s.isoCok Y).injective ?_⟩
  have hz := LinearMap.congr_fun h z
  change s.isoCok Y (s.foldClosedCokerMap31 g hg z) =
    s.isoCok Y (f ((s.isoCok X).symm (s.isoCok X z))) at hz
  exact hz.trans (congrArg (fun v => s.isoCok Y (f v)) ((s.isoCok X).symm_apply_apply z))

#print axioms actualFoldCokerArrowLift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
