import HigherReconstruction.DiagonalBRTVLiteralStandardConeCoker31
import HigherReconstruction.DiagonalBRTVLiteralShiftCoker31

/-! The actual Coker map of the original even matrix and the
literal odd free-reduction map into its own cone Coker. Their
square has the unchanged signs of the actual block d₁. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u v
variable {A : Type u} [CommRing A] {f : A} (Q T : Factor A f)
variable {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
local notation "C₀" => literalConeFactor31 Q T g h hg
local notation "B₀" => BlockCoker31.block31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalEvenMatrixPart_d₁31 (hComm : T.D*g=g*Q.D) (x : Q.size.part A (-1)) :
    literalEvenMatrixPart31 Q T g h 0 (Q.d₁ x) =
      T.d₁ (literalEvenMatrixPart31 Q T g h (-1) x) := by
  apply Subtype.ext
  change g.mulVec (Q.D.mulVec x.val)=T.D.mulVec (g.mulVec x.val)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hComm]

def literalConeSourceCokerMap31 (hComm : T.D*g=g*Q.D) : Q.cok →ₗ[A] T.cok :=
  (LinearMap.range Q.d₁).mapQ (LinearMap.range T.d₁) (literalEvenMatrixPart31 Q T g h 0) (by
    rintro y ⟨x,rfl⟩
    exact ⟨literalEvenMatrixPart31 Q T g h (-1) x,(literalEvenMatrixPart_d₁31 Q T h hComm x).symm⟩)

theorem literalConeSourceCokerMap_mk31 (x : Q.size.part A 0) :
    literalConeSourceCokerMap31 Q T h hg ((LinearMap.range Q.d₁).mkQ x) =
      (LinearMap.range T.d₁).mkQ (literalEvenMatrixPart31 Q T g h 0 x) := rfl

def literalConeCokerBottomRaw31 : Q.size.part A (-1) →ₗ[A] (C₀).cok :=
  (literalConeCokerEquiv31 Q T h hg).symm.toLinearMap.comp
    ((LinearMap.range (B₀)).mkQ.comp ((0 : Q.size.part A (-1) →ₗ[A] T.size.part A 0).prod LinearMap.id))

def literalConeCokerBottom31 : literalShiftFree31 Q →ₗ[A] (C₀).cok :=
  (LinearMap.range (literalShiftScalar31 Q)).liftQ (literalConeCokerBottomRaw31 Q T h hg) (by
    rintro p ⟨x,rfl⟩
    change literalConeCokerBottomRaw31 Q T h hg (f • x)=0
    rw [map_smul]
    exact (C₀).killed _)

theorem literalConeCokerBottom_mk31 (u : Q.size.part A (-1)) :
    literalConeCokerBottom31 Q T h hg ((LinearMap.range (literalShiftScalar31 Q)).mkQ u) =
      (literalConeCokerEquiv31 Q T h hg).symm ((LinearMap.range (B₀)).mkQ (0,u)) := rfl

theorem literalConeCokerIncl_equivRead31 (w : T.cok) :
    literalConeCokerEquiv31 Q T h hg (literalConeCokerIncl31 Q T h hg w) =
      BlockCoker31.incl31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0) w :=
  (literalConeCokerEquiv31 Q T h hg).apply_symm_apply _

theorem literalConeCoker_pushSquare31 (x : Q.cok) :
    literalConeCokerBottom31 Q T h hg (literalShiftIncl31 Q x) =
      literalConeCokerIncl31 Q T h hg (literalConeSourceCokerMap31 Q T h hg x) := by
  obtain ⟨a,rfl⟩ := (LinearMap.range Q.d₁).mkQ_surjective x
  change literalConeCokerBottom31 Q T h hg (literalShiftIncl31 Q ((LinearMap.range Q.d₁).mkQ a)) =
    literalConeCokerIncl31 Q T h hg (literalConeSourceCokerMap31 Q T h hg ((LinearMap.range Q.d₁).mkQ a))
  rw [literalShiftIncl_mk31,literalConeCokerBottom_mk31,literalConeSourceCokerMap_mk31]
  apply (literalConeCokerEquiv31 Q T h hg).injective
  rw [LinearEquiv.apply_symm_apply,literalConeCokerIncl_equivRead31,BlockCoker31.incl_mk31]
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨(0,-a),Prod.ext ?_ ?_⟩
  · change T.d₁ 0 + literalEvenMatrixPart31 Q T g h 0 (-a) =
      0-literalEvenMatrixPart31 Q T g h 0 a
    rw [map_zero,zero_add,map_neg,zero_sub]
  · change (-Q.d₀) (-a) = Q.d₀ a - 0
    rw [LinearMap.neg_apply,map_neg,neg_neg,sub_zero]

#print axioms literalEvenMatrixPart_d₁31
#print axioms literalConeSourceCokerMap31
#print axioms literalConeCokerBottom31
#print axioms literalConeCokerBottom_mk31
#print axioms literalConeCokerIncl_equivRead31
#print axioms literalConeCoker_pushSquare31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
