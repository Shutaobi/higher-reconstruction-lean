import HigherReconstruction.DiagonalBRTVLiteralConeRPushout31
import HigherReconstruction.DiagonalBRTVLiteralConeMarkedCokerInclusionR31
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F)
variable {g : Matrix T.size.idx Q.size.idx (P k I)}
variable (h : g ∈ Q.size.entries T.size (P k I) 0) (hg : T.D * g = g * Q.D)

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

/-- In the specified ordinary module model the augmentation from the two-term roof
is an isomorphism in degree zero. It reads every original pair, not just its class
up to an unspecified isomorphism of the cone object. -/
theorem originalConeRoofHZero_marked21 :
    let a := literalConeCokerSourceR31 s Q T h hg
    let j := literalShiftInclR31 s Q
    let b := literalConeCokerInclR31 s Q T h hg
    let v := literalConeCokerBottomR31 s Q T h hg
    let d := LinearMap.prod a (-j)
    let ε := LinearMap.coprod b v
    s.onLiteralClosedCoker31 (literalConeInput31 (algebraMap k (P k I)) Q T h hg) = a ∧
      ∃ e : (((s.entryCok T).M × (s.literalShiftFreeCoh31 Q).M) ⧸ LinearMap.range d)
        ≃ₗ[R] (s.entryCok (Factor.literalConeFactor31 Q T g h hg)).M,
        ∀ z, e ((LinearMap.range d).mkQ z) = ε z := by
  let a := literalConeCokerSourceR31 s Q T h hg
  let j := literalShiftInclR31 s Q
  let b := literalConeCokerInclR31 s Q T h hg
  let v := literalConeCokerBottomR31 s Q T h hg
  let d := LinearMap.prod a (-j)
  let ε := LinearMap.coprod b v
  let K := LinearMap.range d
  refine ⟨literalConeInput_onCokerR31 s Q T h hg, ?_⟩
  have sq (x : (s.entryCok Q).M) : b (a x) = v (j x) :=
    (literalConeCokerPushSquareR31 s Q T h hg x).symm
  have hK : K ≤ LinearMap.ker ε := by
    rintro _ ⟨x, rfl⟩
    change b (a x) + v (-(j x)) = 0
    rw [map_neg, sq x, add_neg_cancel]
  let r := K.liftQ ε hK
  let u₁ := K.mkQ.comp (LinearMap.inl R (s.entryCok T).M (s.literalShiftFreeCoh31 Q).M)
  let u₂ := K.mkQ.comp (LinearMap.inr R (s.entryCok T).M (s.literalShiftFreeCoh31 Q).M)
  have compatible (x : (s.entryCok Q).M) : u₁ (a x) = u₂ (j x) := by
    change K.mkQ (a x, 0) = K.mkQ (0, j x)
    apply (Submodule.Quotient.eq K).mpr
    refine ⟨x, Prod.ext ?_ ?_⟩
    · change a x = a x - 0
      exact (sub_zero _).symm
    · change -(j x) = 0 - j x
      exact (zero_sub _).symm
  obtain ⟨l, hl, _⟩ := literalConeCoker_isPushoutR31 s Q T h hg u₁ u₂ compatible
  have pair (z : (s.entryCok T).M × (s.literalShiftFreeCoh31 Q).M) :
      l (ε z) = K.mkQ z := by
    rcases z with ⟨y, t⟩
    calc
      _ = l (b y) + l (v t) := map_add l _ _
      _ = u₁ y + u₂ t := congrArg₂ (· + ·) (hl.1 y) (hl.2 t)
      _ = K.mkQ ((y, 0) + (0, t)) := (map_add K.mkQ _ _).symm
      _ = K.mkQ (y, t) := congrArg K.mkQ (Prod.ext (add_zero y) (zero_add t))
  have leftInv : l.comp r = LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨p, rfl⟩ := K.mkQ_surjective z
    exact pair p
  have h₁ (y : (s.entryCok T).M) : (r.comp l) (b y) = b y := by
    calc
      _ = r (u₁ y) := congrArg r (hl.1 y)
      _ = b y + v 0 := rfl
      _ = b y := (congrArg (b y + ·) (map_zero v)).trans (add_zero _)
  have h₂ (z : (s.literalShiftFreeCoh31 Q).M) : (r.comp l) (v z) = v z := by
    calc
      _ = r (u₂ z) := congrArg r (hl.2 z)
      _ = b 0 + v z := rfl
      _ = v z := (congrArg (· + v z) (map_zero b)).trans (zero_add _)
  obtain ⟨w, _, hw⟩ := literalConeCoker_isPushoutR31 s Q T h hg b v sq
  have rightInv : r.comp l = LinearMap.id :=
    (hw (r.comp l) ⟨h₁, h₂⟩).trans (hw LinearMap.id ⟨fun _ => rfl, fun _ => rfl⟩).symm
  exact ⟨LinearEquiv.ofLinear r l rightInv leftInv, fun _ => rfl⟩

#print axioms originalConeRoofHZero_marked21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
