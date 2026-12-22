import HigherReconstruction.DiagonalBRTVLiteralStandardConeDOne31
import HigherReconstruction.DiagonalBRTVLiteralBlockCokerConjugacy31
import HigherReconstruction.DiagonalBRTVLiteralBlockCokerExact31
import HigherReconstruction.DiagonalBRTVMatrixReal

/-! The standard literal MF cone has its actual ordinary Coker
short exact sequence, with the original inclusion and projection.
Both quotients are the region already used by the literal model. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q T : Factor A f)
variable {g : Matrix T.size.idx Q.size.idx A}
    (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000
local notation "C₀" => literalConeFactor31 Q T g h hg
local notation "B₀" => BlockCoker31.block31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)

def literalConeCokerEquiv31 : (C₀).cok ≃ₗ[A]
    ((T.size.part A 0 × Q.size.part A (-1)) ⧸ LinearMap.range (B₀)) :=
  BlockCoker31.cokerConjugateEquiv31 (C₀).d₁ (B₀)
    (literalConePartsEquiv31 Q T (-1) 0 (by decide)) (literalConePartsEquiv31 Q T 0 (-1) (by decide))
    (literalConeFactor_d₁_block31 Q T h hg)

private theorem literalConeCokerEquiv_mkTyped31 (w : (C₀).size.part A 0) :
    literalConeCokerEquiv31 Q T h hg ((LinearMap.range (C₀).d₁).mkQ w) =
      (LinearMap.range (B₀)).mkQ (literalConePartsEquiv31 Q T 0 (-1) (by decide) w) :=
  BlockCoker31.cokerConjugateEquiv_mk31 (C₀).d₁ (B₀)
    (literalConePartsEquiv31 Q T (-1) 0 (by decide)) (literalConePartsEquiv31 Q T 0 (-1) (by decide))
    (literalConeFactor_d₁_block31 Q T h hg) w

def literalConeCokerIncl31 : T.cok →ₗ[A] (C₀).cok :=
  ((literalConeCokerEquiv31 Q T h hg).symm.toLinearMap).comp
    (BlockCoker31.incl31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0))

def literalConeCokerProj31 : (C₀).cok →ₗ[A] (Q.size.part A (-1) ⧸ LinearMap.range (-Q.d₀)) :=
  (BlockCoker31.proj31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)).comp
    ((literalConeCokerEquiv31 Q T h hg).toLinearMap)

theorem literalConeCokerIncl_mk31 (y : T.size.part A 0) :
    literalConeCokerIncl31 Q T h hg ((LinearMap.range T.d₁).mkQ y) =
      (LinearMap.range (C₀).d₁).mkQ ((literalConePartsEquiv31 Q T 0 (-1) (by decide)).symm (y,0)) := by
  apply (literalConeCokerEquiv31 Q T h hg).injective
  change literalConeCokerEquiv31 Q T h hg ((literalConeCokerEquiv31 Q T h hg).symm _)=_
  rw [LinearEquiv.apply_symm_apply,BlockCoker31.incl_mk31]
  let p := literalConePartsEquiv31 Q T 0 (-1) (by decide)
  calc
    _ = (LinearMap.range (B₀)).mkQ (p (p.symm (y,0))) :=
      (congrArg (LinearMap.range (B₀)).mkQ (p.apply_symm_apply (y,0))).symm
    _ = _ := (literalConeCokerEquiv_mkTyped31 Q T h hg (p.symm (y,0))).symm

theorem literalConeCokerProj_mk31 (w : (C₀).size.part A 0) :
    literalConeCokerProj31 Q T h hg ((LinearMap.range (C₀).d₁).mkQ w) =
      (LinearMap.range (-Q.d₀)).mkQ (literalConePartsEquiv31 Q T 0 (-1) (by decide) w).2 := by
  let p := BlockCoker31.proj31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)
  change p (literalConeCokerEquiv31 Q T h hg ((LinearMap.range (C₀).d₁).mkQ w)) = _
  calc
    _ = p ((LinearMap.range (B₀)).mkQ (literalConePartsEquiv31 Q T 0 (-1) (by decide) w)) :=
      congrArg (fun z => p z) (literalConeCokerEquiv_mkTyped31 Q T h hg w)
    _ = _ := BlockCoker31.proj_mk31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)
      (literalConePartsEquiv31 Q T 0 (-1) (by decide) w)

theorem literalConeCokerIncl_injective31 (hf : Function.Injective (fun a : A => f*a)) :
    Function.Injective (literalConeCokerIncl31 Q T h hg) :=
  (literalConeCokerEquiv31 Q T h hg).symm.injective.comp
    (BlockCoker31.incl_injective31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)
      (literalConeLowerBlock_injective31 Q hf))

theorem literalConeCokerProj_surjective31 :
    Function.Surjective (literalConeCokerProj31 Q T h hg) :=
  (BlockCoker31.proj_surjective31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)).comp
    (literalConeCokerEquiv31 Q T h hg).surjective

theorem literalConeCoker_middleExact31 (z : (C₀).cok) :
    literalConeCokerProj31 Q T h hg z=0 ↔ ∃ w, literalConeCokerIncl31 Q T h hg w=z := by
  let e := literalConeCokerEquiv31 Q T h hg
  change BlockCoker31.proj31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0) (e z)=0 ↔
    ∃ w, e.symm (BlockCoker31.incl31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0) w)=z
  rw [BlockCoker31.middleExact31]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,(congrArg e.symm hw).trans (e.symm_apply_apply z)⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,(e.apply_symm_apply _).symm.trans (congrArg e hw)⟩

#print axioms literalConeCokerEquiv31
#print axioms literalConeCokerIncl_mk31
#print axioms literalConeCokerProj_mk31
#print axioms literalConeCokerIncl_injective31
#print axioms literalConeCokerProj_surjective31
#print axioms literalConeCoker_middleExact31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
