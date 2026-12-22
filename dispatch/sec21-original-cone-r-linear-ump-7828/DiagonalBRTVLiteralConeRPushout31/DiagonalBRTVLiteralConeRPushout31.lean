import HigherReconstruction.DiagonalBRTVFibreDescendMapArbitraryTarget31
import HigherReconstruction.DiagonalBRTVLiteralConeRPushoutMaps31
import HigherReconstruction.DiagonalBRTVLiteralConeCokerPushout31

/-! The original Coker square is a pushout already in R-modules,
not just ambient P-modules. Apply the actual P proof to the literal
restriction of an arbitrary target R-module and use the same π. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F)
variable {g : Matrix T.size.idx Q.size.idx (P k I)}
  (h : g ∈ Q.size.entries T.size (P k I) 0) (hg : T.D*g=g*Q.D)
local notation "C₀" => Factor.literalConeFactor31 Q T g h hg
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

variable {M : Type u} [AddCommGroup M] [Module R M]

theorem literalConeCoker_isPushoutR31
    (u : (s.entryCok T).M →ₗ[R] M) (v : (s.literalShiftFreeCoh31 Q).M →ₗ[R] M)
    (sq : ∀ x, u (literalConeCokerSourceR31 s Q T h hg x)=v (literalShiftInclR31 s Q x)) :
    ∃! w : (s.entryCok (C₀)).M →ₗ[R] M,
      (∀ y, w (literalConeCokerInclR31 s Q T h hg y)=u y) ∧
      (∀ y, w (literalConeCokerBottomR31 s Q T h hg y)=v y) := by
  letI : Module (P k I) M := Module.compHom M s.π.toRingHom
  let u' := restrictOriginalDescendedMap31 s T.killed u
  let v' := restrictOriginalDescendedMap31 s (Factor.literalShiftFree_killed31 Q) v
  have hs : ∀ x, u' (Factor.literalConeSourceCokerMap31 Q T h hg x)=v' (Factor.literalShiftIncl31 Q x) :=
    sq
  obtain ⟨w',hwp,hwu⟩ := Factor.literalConeCoker_isPushout31 Q T h hg u' v' hs
  let w := fromOriginalRestrictedMap31 s (C₀).killed w'
  refine ⟨w,⟨hwp.1,hwp.2⟩,?_⟩
  intro a ha
  let a' := restrictOriginalDescendedMap31 s (C₀).killed a
  have he : a'=w' := hwu a' ha
  apply LinearMap.ext
  intro x
  exact congrArg (fun b : (C₀).cok →ₗ[P k I] M => b x) he

#print axioms literalConeCoker_isPushoutR31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
