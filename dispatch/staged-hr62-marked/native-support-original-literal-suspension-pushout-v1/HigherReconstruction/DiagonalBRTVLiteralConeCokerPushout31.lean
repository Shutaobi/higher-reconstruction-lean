import HigherReconstruction.DiagonalBRTVLiteralConeCokerPushoutMaps31

/-! Universal pushout on the actual ordinary Coker modules.
This verifies the extension for the same literal f and the
geometrically relevant original suspension free reduction. -/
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

variable {M : Type u} [AddCommGroup M] [Module A M]

theorem literalConeCoker_isPushout31
    (u : T.cok →ₗ[A] M) (v : literalShiftFree31 Q →ₗ[A] M)
    (sq : ∀ x, u (literalConeSourceCokerMap31 Q T h hg x)=v (literalShiftIncl31 Q x)) :
    ∃! w : (C₀).cok →ₗ[A] M,
      (∀ y, w (literalConeCokerIncl31 Q T h hg y)=u y) ∧
      (∀ y, w (literalConeCokerBottom31 Q T h hg y)=v y) := by
  let e := literalConeCokerEquiv31 Q T h hg
  let qY := (LinearMap.range T.d₁).mkQ
  let qB := (LinearMap.range (B₀)).mkQ
  let qF := (LinearMap.range (literalShiftScalar31 Q)).mkQ
  let l : (T.size.part A 0 × Q.size.part A (-1)) →ₗ[A] M :=
    (u.comp (qY.comp (LinearMap.fst _ _ _)))+(v.comp (qF.comp (LinearMap.snd _ _ _)))
  have hk : LinearMap.range (B₀) ≤ LinearMap.ker l := by
    rintro w ⟨⟨y,x⟩,rfl⟩
    have zy : qY (T.d₁ y)=0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩
    have hsq := sq ((LinearMap.range Q.d₁).mkQ x)
    rw [literalConeSourceCokerMap_mk31,literalShiftIncl_mk31] at hsq
    change u (qY (T.d₁ y+literalEvenMatrixPart31 Q T g h 0 x)) + v (qF ((-Q.d₀) x))=0
    rw [map_add,zy,zero_add,LinearMap.neg_apply,map_neg,map_neg,hsq,add_neg_cancel]
  let w : (C₀).cok →ₗ[A] M := ((LinearMap.range (B₀)).liftQ l hk).comp e.toLinearMap
  have wy (y : T.cok) : w (literalConeCokerIncl31 Q T h hg y)=u y := by
    obtain ⟨a,rfl⟩ := (LinearMap.range T.d₁).mkQ_surjective y
    change (LinearMap.range (B₀)).liftQ l hk (e (literalConeCokerIncl31 Q T h hg (qY a)))=u (qY a)
    rw [literalConeCokerIncl_equivRead31,BlockCoker31.incl_mk31]
    change u (qY a)+v (qF 0)=u (qY a)
    rw [map_zero,map_zero,add_zero]
  have wf (y : literalShiftFree31 Q) : w (literalConeCokerBottom31 Q T h hg y)=v y := by
    obtain ⟨b,rfl⟩ := (LinearMap.range (literalShiftScalar31 Q)).mkQ_surjective y
    change (LinearMap.range (B₀)).liftQ l hk (e (literalConeCokerBottom31 Q T h hg (qF b)))=v (qF b)
    rw [literalConeCokerBottom_mk31,LinearEquiv.apply_symm_apply]
    change u (qY 0)+v (qF b)=v (qF b)
    rw [map_zero,map_zero,zero_add]
  refine ⟨w,⟨wy,wf⟩,?_⟩
  intro w' hw'
  apply LinearMap.ext
  intro z
  obtain ⟨⟨a,b⟩,hab⟩ := (LinearMap.range (B₀)).mkQ_surjective (e z)
  have hz : literalConeCokerIncl31 Q T h hg (qY a)+literalConeCokerBottom31 Q T h hg (qF b)=z := by
    apply e.injective
    rw [map_add,literalConeCokerIncl_equivRead31,BlockCoker31.incl_mk31,
      literalConeCokerBottom_mk31,LinearEquiv.apply_symm_apply]
    change qB (a,0)+qB (0,b)=e z
    rw [← map_add]
    exact hab
  rw [← hz,map_add,map_add,hw'.1,hw'.2,wy,wf]

#print axioms literalConeCoker_isPushout31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
