import HigherReconstruction.DiagonalBRTVLiteralConeCokerRInclusionExact31
import HigherReconstruction.DiagonalBRTVLiteralConeCokerRPositiveExact31
import HigherReconstruction.DiagonalBRTVLiteralConeMarkedCokerInclusionR31

/-! The original native Test inclusion and positive shifted
connecting map, after the actual ordinary Coker over R, are
injective, exact in the middle, and surjective on the same
original modules. The target is the actual suspended factor's
Coker. This is an ordinary short exact mapping interface,
not an assertion about derived or geometric triangles. -/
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
local notation "S₀" => Factor.literalSuspendFactor31 Q
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalConeNativeInclCokerR31 : (s.entryCok T).M →ₗ[R] (s.entryCok (C₀)).M :=
  s.onLiteralClosedCoker31 (literalConeInclusion31 (algebraMap k (P k I)) Q T h hg)

def literalConeNativeShiftProjCokerR31 : (s.entryCok (C₀)).M →ₗ[R] (s.entryCok (S₀)).M :=
  s.onLiteralClosedCoker31 (literalConeShiftProj31 (algebraMap k (P k I)) Q T h hg)

theorem literalConeNativeInclCokerR_injective31
    (hf : Function.Injective (fun a : P k I => F*a)) :
    Function.Injective (literalConeNativeInclCokerR31 s Q T h hg) := by
  unfold literalConeNativeInclCokerR31
  rw [literalConeIncl_onCokerR31]
  exact literalConeCokerInclR_injective_of_regular31 s Q T h hg hf

theorem literalConeNativeShiftProjCokerR_surjective31 :
    Function.Surjective (literalConeNativeShiftProjCokerR31 s Q T h hg) := by
  intro z
  let e := literalSuspendCokerR31 s Q
  obtain ⟨x,hx⟩ := literalConeCokerProjR_positive_surjective31 s Q T h hg (e z)
  refine ⟨x,e.injective ?_⟩
  exact (literalConeShiftProj_onCoker31 s Q T h hg x).trans hx

theorem literalConeNativeCokerR_middleExact31 (x : (s.entryCok (C₀)).M) :
    literalConeNativeShiftProjCokerR31 s Q T h hg x = 0 ↔
      ∃ y, literalConeNativeInclCokerR31 s Q T h hg y = x := by
  let e := literalSuspendCokerR31 s Q
  have hp : e (literalConeNativeShiftProjCokerR31 s Q T h hg x) =
      literalConeCokerProjR31 s Q T h hg x :=
    literalConeShiftProj_onCoker31 s Q T h hg x
  have hz : literalConeNativeShiftProjCokerR31 s Q T h hg x = 0 ↔
      literalConeCokerProjR31 s Q T h hg x = 0 := by
    constructor
    · intro h0
      exact hp.symm.trans ((congrArg e h0).trans (map_zero e))
    · intro h0
      exact e.injective (hp.trans (h0.trans (map_zero e).symm))
  have hi : literalConeNativeInclCokerR31 s Q T h hg = literalConeCokerInclR31 s Q T h hg :=
    literalConeIncl_onCokerR31 s Q T h hg
  rw [hi]
  exact hz.trans (literalConeCokerR_positive_middleExact31 s Q T h hg x)

#print axioms literalConeNativeInclCokerR_injective31
#print axioms literalConeNativeShiftProjCokerR_surjective31
#print axioms literalConeNativeCokerR_middleExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
