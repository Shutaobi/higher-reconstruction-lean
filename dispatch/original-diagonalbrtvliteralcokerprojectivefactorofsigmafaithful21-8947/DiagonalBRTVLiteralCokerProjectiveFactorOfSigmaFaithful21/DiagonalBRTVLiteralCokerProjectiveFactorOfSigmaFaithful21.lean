import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31
import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31
import HigherReconstruction.DiagonalBRTVOriginalLiteralStableClasses31

/-! The same two literal cokernels, with their original closed lifts.
Test a difference against the particular canonical ordinary Sigma,
then read the actual finite-projective factor from equality of its
source classes. Faithfulness of this Sigma is supplied in the next
module by the already verified finite quartet. -/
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
  let A : Table.OriginalHZeroObj31 (ℒ) := ⟨Q⟩
  let B : Table.OriginalHZeroObj31 (ℒ) := ⟨T⟩
  let π := (S₀).coh.fromMap (M:=s.entryCok Q.down) (N:=s.entryCok T.down)
  obtain ⟨x,hx⟩ := s.originalLiteralCoker_lift31 (Q:=Q) (T:=T) a.nonzerodivisor f
  obtain ⟨y,hy⟩ := s.originalLiteralCoker_lift31 (Q:=Q) (T:=T) a.nonzerodivisor g
  let x₀ : A ⟶ B := Table.degreeZero x
  let y₀ : A ⟶ B := Table.degreeZero y
  have hreaderX : Sigma.map x₀ = π (s.onLiteralClosedCoker31 x) :=
    actualSYReferenceLiteralCokerFunctor_read31 k s a x
  have hreaderY : Sigma.map y₀ = π (s.onLiteralClosedCoker31 y) :=
    actualSYReferenceLiteralCokerFunctor_read31 k s a y
  have him : Sigma.map x₀ = Sigma.map y₀ := calc
    _ = π (s.onLiteralClosedCoker31 x) := hreaderX
    _ = π f := congrArg (fun z => π z) hx
    _ = π g := same
    _ = π (s.onLiteralClosedCoker31 y) := (congrArg (fun z => π z) hy).symm
    _ = _ := hreaderY.symm
  have hxy : Table.degreeZero x = Table.degreeZero y := Sigma.map_injective him
  obtain ⟨P₀,hP,α,β,hαβ⟩ :=
    (s.originalLiteralStableCoker_class_iff31 x y a.nonzerodivisor).mp hxy
  exact ⟨P₀,hP,α,β,by simpa only [hx,hy] using hαβ⟩

#print axioms actualSYReferenceLiteralCoker_projectiveFactor_of_faithful21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
