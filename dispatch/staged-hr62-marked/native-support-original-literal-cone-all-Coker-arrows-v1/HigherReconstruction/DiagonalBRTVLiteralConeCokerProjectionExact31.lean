import HigherReconstruction.DiagonalBRTVLiteralConeMarkedCokerProj31
import HigherReconstruction.DiagonalBRTVLiteralConeCokerPushoutMaps31

/-! The positive geometric output agrees with the original
suspension projection, on the same actual pushout, and has
the same kernel and surjectivity as the signed projection. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q T : Factor A f)
variable {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
local notation "C₀" => literalConeFactor31 Q T g h hg
local notation "B₀" => BlockCoker31.block31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalShiftCokRemoveSign_bij31 : Function.Bijective (literalShiftCokRemoveSign31 Q) := by
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := (LinearMap.range (-Q.d₀)).mkQ_surjective x
    obtain ⟨b,rfl⟩ := (LinearMap.range (-Q.d₀)).mkQ_surjective y
    rw [literalShiftCokRemoveSign_mk31,literalShiftCokRemoveSign_mk31] at he
    apply (Submodule.Quotient.eq _).mpr
    rw [literalShiftCok_rangeNeg31 Q]
    exact (Submodule.Quotient.eq _).mp he
  · intro x
    obtain ⟨a,rfl⟩ := (LinearMap.range Q.d₀).mkQ_surjective x
    exact ⟨(LinearMap.range (-Q.d₀)).mkQ a,literalShiftCokRemoveSign_mk31 Q a⟩

theorem literalConeCokerProjPositive_surjective31 :
    Function.Surjective (literalConeCokerProjPositive31 Q T h hg) :=
  (literalShiftCokRemoveSign_bij31 Q).surjective.comp (literalConeCokerProj_surjective31 Q T h hg)

theorem literalConeCokerProjPositive_exact31 (x : (C₀).cok) :
    literalConeCokerProjPositive31 Q T h hg x=0 ↔ ∃ y, literalConeCokerIncl31 Q T h hg y=x := by
  have e : literalConeCokerProjPositive31 Q T h hg x=0 ↔ literalConeCokerProj31 Q T h hg x=0 := by
    change literalShiftCokRemoveSign31 Q (literalConeCokerProj31 Q T h hg x)=0 ↔ _
    rw [← map_zero (literalShiftCokRemoveSign31 Q)]
    exact (literalShiftCokRemoveSign_bij31 Q).injective.eq_iff
  exact e.trans (literalConeCoker_middleExact31 Q T h hg x)

theorem literalConeBottom_mkOriginalPart31 (z : Q.size.part A (-1)) :
    literalConeCokerBottom31 Q T h hg ((LinearMap.range (literalShiftScalar31 Q)).mkQ z) =
      (LinearMap.range (C₀).d₁).mkQ ((literalConePartsEquiv31 Q T 0 (-1) (by decide)).symm (0,z)) := by
  apply (literalConeCokerEquiv31 Q T h hg).injective
  rw [literalConeCokerBottom_mk31,LinearEquiv.apply_symm_apply]
  change _ = BlockCoker31.cokerConjugateEquiv31 (C₀).d₁ (B₀) _ _ _
    ((LinearMap.range (C₀).d₁).mkQ ((literalConePartsEquiv31 Q T 0 (-1) (by decide)).symm (0,z)))
  rw [BlockCoker31.cokerConjugateEquiv_mk31,LinearEquiv.apply_symm_apply]

theorem literalConeCokerProjPositive_bottom31 (z : literalShiftFree31 Q) :
    literalConeCokerProjPositive31 Q T h hg (literalConeCokerBottom31 Q T h hg z) =
      literalShiftProj31 Q z := by
  obtain ⟨x,rfl⟩ := (LinearMap.range (literalShiftScalar31 Q)).mkQ_surjective z
  rw [literalConeBottom_mkOriginalPart31,literalConeCokerProjPositive_mk31,
    LinearEquiv.apply_symm_apply,literalShiftProj_mk31]

#print axioms literalShiftCokRemoveSign_bij31
#print axioms literalConeCokerProjPositive_surjective31
#print axioms literalConeCokerProjPositive_exact31
#print axioms literalConeBottom_mkOriginalPart31
#print axioms literalConeCokerProjPositive_bottom31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
