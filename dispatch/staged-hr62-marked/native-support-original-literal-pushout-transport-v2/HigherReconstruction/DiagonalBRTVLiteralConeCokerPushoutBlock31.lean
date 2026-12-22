import HigherReconstruction.DiagonalBRTVLiteralConeCokerPushoutMaps31
import HigherReconstruction.DiagonalBRTVLiteralBlockCokerPushoutRaw31
import HigherReconstruction.DiagonalBRTVLinearExtensionsTransport31

/-! Apply the checked raw signed-block extension to the same two
original representative maps. Only the canonical block quotient
is the extension target here; its original Coker conjugacy is a
separate final ordinary transport. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q T : Factor A f)
variable {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
local notation "B₀" => BlockCoker31.block31 T.d₁ (-Q.d₀) (literalEvenMatrixPart31 Q T g h 0)
local notation "J₀" => LinearMap.range (literalShiftScalar31 Q)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalConeCokerRawPushoutRight31 :
    literalShiftFree31 Q →ₗ[A] ((T.size.part A 0 × Q.size.part A (-1)) ⧸ LinearMap.range (B₀)) :=
  (literalConeCokerEquiv31 Q T h hg).toLinearMap.comp (literalConeCokerBottom31 Q T h hg)

theorem literalConeCokerRawPushoutRight_mk31 (x : Q.size.part A (-1)) :
    literalConeCokerRawPushoutRight31 Q T h hg ((J₀).mkQ x) = (LinearMap.range (B₀)).mkQ (0,x) := by
  let e := literalConeCokerEquiv31 Q T h hg
  calc
    _ = e (e.symm ((LinearMap.range (B₀)).mkQ (0,x))) :=
      congrArg e (literalConeCokerBottom_mk31 Q T h hg x)
    _ = _ := e.apply_symm_apply _

variable {M : Type u} [AddCommGroup M] [Module A M]

theorem literalConeCokerRawPushout_compat31
    (u : T.cok →ₗ[A] M) (v : literalShiftFree31 Q →ₗ[A] M)
    (sq : ∀ x, u (literalConeSourceCokerMap31 Q T h hg x) = v (literalShiftIncl31 Q x))
    (x : Q.size.part A 0) :
    u ((LinearMap.range T.d₁).mkQ (literalEvenMatrixPart31 Q T g h 0 x)) =
      v ((J₀).mkQ (Q.d₀ x)) := by
  have e := sq ((LinearMap.range Q.d₁).mkQ x)
  rw [literalConeSourceCokerMap_mk31,literalShiftIncl_mk31] at e
  exact e

theorem literalConeCoker_isPushoutInBlock31
    (u : T.cok →ₗ[A] M) (v : literalShiftFree31 Q →ₗ[A] M)
    (sq : ∀ x, u (literalConeSourceCokerMap31 Q T h hg x) = v (literalShiftIncl31 Q x)) :
    ∃! w, BlockCoker31.linearPairExtensions31 (BlockCoker31.incl31 T.d₁ (-Q.d₀)
      (literalEvenMatrixPart31 Q T g h 0)) (literalConeCokerRawPushoutRight31 Q T h hg) u v w :=
  BlockCoker31.blockCokerIsPushoutOnBlock31 T.d₁ Q.d₀ (literalEvenMatrixPart31 Q T g h 0) (J₀)
    u v (literalConeCokerRawPushoutRight31 Q T h hg)
    (literalConeCokerRawPushoutRight_mk31 Q T h hg)
    (literalConeCokerRawPushout_compat31 Q T h hg u v sq)

#print axioms literalConeCokerRawPushoutRight_mk31
#print axioms literalConeCokerRawPushout_compat31
#print axioms literalConeCoker_isPushoutInBlock31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
