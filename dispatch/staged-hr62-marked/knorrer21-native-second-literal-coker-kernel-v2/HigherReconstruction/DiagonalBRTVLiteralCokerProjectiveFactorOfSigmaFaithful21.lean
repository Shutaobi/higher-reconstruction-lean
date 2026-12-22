import HigherReconstruction.DiagonalBRTVLiteralCokerProjectiveFactorOfTypedPairRead21
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31

/-! Only the literal same-pair representative read and faithfulness
adapter. The projective-factor argument runs separately at an explicit
carrier and does not elaborate any world or projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita

universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
private abbrev literalCokerKernelTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalCokerKernelTable21 k F
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "Σ₀" => actualSYReferenceLiteralCokerFunctor31 k s a
set_option maxRecDepth 4500

theorem actualSYReferenceLiteralCoker_projectiveFactor_of_faithful21
    (hSigma : (Σ₀).Faithful) (Q T : Z2.Label F)
    (f g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
    (same : (S₀).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) f =
      (S₀).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g) :
    ∃ P₀ : Coh R, Module.Projective R P₀.M ∧
      ∃ (α : (s.entryCok Q.down).M →ₗ[R] P₀.M)
        (β : P₀.M →ₗ[R] (s.entryCok T.down).M), f - g = β.comp α := by
  let Sigma := (Σ₀)
  letI : Sigma.Faithful := hSigma
  let X : Table.OriginalHZeroObj31 (ℒ) := ⟨Q⟩
  let Y : Table.OriginalHZeroObj31 (ℒ) := ⟨T⟩
  let c := actualSYReferenceLiteralCokerHom31 k s (Q:=Q) (T:=T)
  let r := (S₀).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
  have hi : Function.Injective c := by
    intro x y h
    have hxy : Sigma.map (X:=X) (Y:=Y) x = Sigma.map (X:=X) (Y:=Y) y := h
    exact Sigma.map_injective hxy
  exact s.literalCokerProjectiveFactor_of_typedPairRead21 Q T a.nonzerodivisor
    (fun v => r v) c (fun z => actualSYReferenceLiteralCokerHom_cls31 k s a z) hi f g same

#print axioms actualSYReferenceLiteralCoker_projectiveFactor_of_faithful21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
