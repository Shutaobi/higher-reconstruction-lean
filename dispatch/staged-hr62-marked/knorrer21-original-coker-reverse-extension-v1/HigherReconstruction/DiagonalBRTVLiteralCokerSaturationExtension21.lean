import HigherReconstruction.DiagonalBRTVLiteralSignedCokerConflationRealizeCone21
import HigherReconstruction.DiagonalBRTVLiteralDoubleSuspendCokerR21
import HigherReconstruction.DiagonalBRTVLiteralSignedSuspensionShiftOne21

/-! The extension rule for the ordinary-isomorphism image of a
predicate on the original literal labels. Reframe the given exact
row only at its two endpoints. Double signed suspension gives the
required right endpoint, and the literal cone normalizer preserves
the original middle and both arrows. No geometric triangle or
marked comparison functor is declared. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita PointRecovery.Morita.Z2
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u

private def literalCokerRefitSliceEnds21
    {R : Type u} [CommRing R] {A' A W B B' : Coh R}
    (eA : A'.M ≃ₗ[R] A.M) (eB : B'.M ≃ₗ[R] B.M)
    (row : Slice R A.M W.M B.M) : Slice R A'.M W.M B'.M where
  i := row.i.comp eA.toLinearMap
  p := eB.symm.toLinearMap.comp row.p
  inj := row.inj.comp eA.injective
  onto := eB.symm.surjective.comp row.onto
  exactness := by
    intro w
    change eB.symm (row.p w) = 0 ↔ ∃ z, row.i (eA z) = w
    constructor
    · intro hw
      have hzero : row.p w = 0 := eB.symm.injective (hw.trans (map_zero eB.symm).symm)
      obtain ⟨x,hx⟩ := (row.exactness w).mp hzero
      obtain ⟨z,hz⟩ := eA.surjective x
      exact ⟨z,(congrArg (fun y : A.M => row.i y) hz).trans hx⟩
    · rintro ⟨z,hz⟩
      have hzero : row.p w = 0 := (row.exactness w).mpr ⟨eA z,hz⟩
      exact (congrArg (fun y : B.M => eB.symm y) hzero).trans (map_zero eB.symm)

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F)
private abbrev literalCokerSaturationTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalCokerSaturationTable21 F

def literalCokerOrdinaryIsoSaturation21 (pred : Z2.Label F → Prop) (W : Coh R) : Prop :=
  ∃ Q, pred Q ∧ Nonempty ((s.entryCok Q.down).M ≃ₗ[R] W.M)

theorem literalCokerSliceRealizeRetainedEnds21 [Fintype I] (aAff : Affine F)
    {A W B : Coh R} (row : Slice R A.M W.M B.M) {U V : Z2.Label F}
    (eU : (s.entryCok U.down).M ≃ₗ[R] A.M)
    (eV : (s.entryCok V.down).M ≃ₗ[R] B.M) :
    let Q : Z2.Label F := ULift.up (Factor.literalSuspendFactor31 V.down)
    ∃ (f : (ℒ).ZMap Q U 0)
      (e : (s.entryCok (literalStandardConeOfClosed21 φ₀ f).down).M ≃ₗ[R] W.M),
      (∀ x, e (s.onLiteralClosedCoker31 (literalStandardTestOfClosed21 φ₀ f).i x) =
        row.i (eU x)) ∧
      (∀ z, row.p (e z) = ((literalDoubleSuspendCokerR21 s V.down).trans eV)
        (s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ f) z)) := by
  dsimp only
  let Q : Z2.Label F := ULift.up (Factor.literalSuspendFactor31 V.down)
  let L := s.entryCok U.down
  let S := s.entryCok (Factor.literalSuspendFactor31 Q.down)
  let r : S.M ≃ₗ[R] B.M := (literalDoubleSuspendCokerR21 s V.down).trans eV
  let bot : Slice R L.M W.M S.M := literalCokerRefitSliceEnds21 eU r row
  obtain ⟨f,_,_,_,e,hi,_,hp⟩ := literalSignedCokerConflation_realizeCone21 s Q U aAff W bot
  refine ⟨f,e,hi,?_⟩
  intro z
  calc
    row.p (e z) = r (bot.p (e z)) := (r.apply_symm_apply (row.p (e z))).symm
    _ = _ := congrArg (fun y : S.M => r y) (hp z)

theorem literalCokerOrdinaryIsoSaturation_extension21 [Fintype I] (aAff : Affine F)
    (pred : Z2.Label F → Prop)
    (hsplit : ∀ {Q T : Z2.Label F} {n : ℤ}, (ℒ).GrSplit Q T n → pred T → pred Q)
    (hcone : ∀ {Q T : Z2.Label F} (f : (ℒ).ZMap Q T 0),
      pred Q → pred T → pred (literalStandardConeOfClosed21 φ₀ f))
    {A W B : Coh R} (row : Slice R A.M W.M B.M)
    (hA : literalCokerOrdinaryIsoSaturation21 s pred A)
    (hB : literalCokerOrdinaryIsoSaturation21 s pred B) :
    literalCokerOrdinaryIsoSaturation21 s pred W := by
  obtain ⟨U,hU,⟨eU⟩⟩ := hA
  obtain ⟨V,hV,⟨eV⟩⟩ := hB
  let Q : Z2.Label F := ULift.up (Factor.literalSuspendFactor31 V.down)
  have hShift : (ℒ).Shift Q V 1 := literalSignedSuspension_isShiftOne21 φ₀ V.down
  have hSplit : (ℒ).GrSplit Q V 1 := by
    obtain ⟨j,p,hj,_⟩ := hShift
    exact ⟨j,p,hj⟩
  have hQ : pred Q := hsplit hSplit hV
  obtain ⟨f,e,_,_⟩ := literalCokerSliceRealizeRetainedEnds21 s aAff row eU eV
  exact ⟨literalStandardConeOfClosed21 φ₀ f,hcone f hQ hU,⟨e⟩⟩

#print axioms literalCokerOrdinaryIsoSaturation21
#print axioms literalCokerSliceRealizeRetainedEnds21
#print axioms literalCokerOrdinaryIsoSaturation_extension21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
