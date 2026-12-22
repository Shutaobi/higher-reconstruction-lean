import HigherReconstruction.DiagonalBRTVCWOmegaProjectiveBoundedTarget31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularCofinal31

/-! Contract the actual image of a bounded projective object in singular
Yoneda. The nullhomotopy is an original cochain: take a primitive of
the same Θ-identity at a sufficiently late Ω-stage and inject it into
the original full singular colimit. No arbitrary H⁰ projection is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom

open DiagonalTower (Chain)
open DiagonalClasses (cycles)
open BoundedSingularStage (Carrier)
open BoundedSingularStageComplex (stageComplex stage_zero_d)
open OmegaArityStrip31 (bounded_projective_omega_large_boundary31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (P B : BoundedCoh R)

theorem projective_full_from_stage_boundary31 (q : ℤ) (s : ℕ)
    (hP : ∀ i : ℤ, Module.Projective R (P.term i).M)
    (x : cycles (stageComplex k P B s) (q+1)) :
    ∃ y : Limit k P B q, differential k P B q y = j k P B (q+1) s x.val := by
  let m := (B.upper-P.lower-(q+1)+1).toNat
  let t := max s m
  have hs : s ≤ t := le_max_left s m
  have ht : m ≤ t := le_max_right s m
  have hlt : B.upper < P.lower + (q+1) + (t : ℤ) := by
    dsimp only [m] at ht
    omega
  let z : Carrier k P B t (q+1) := rise k P B (q+1) s t hs x.val
  have hx : (stageComplex k P B s).d (q+1) x.val = 0 := x.property
  have hz : (stageComplex k P B t).d (q+1) z = 0 := by
    change (stageComplex k P B t).d (q+1) ((riseChain31 k P B hs).app (q+1) x.val) = 0
    rw [(riseChain31 k P B hs).comm, hx, map_zero]
  obtain ⟨b,hb⟩ := bounded_projective_omega_large_boundary31 k P B q t hP hlt z hz
  refine ⟨j k P B q t b, ?_⟩
  rw [differential_j, hb]
  exact j_rise31 k P B (q+1) hs x.val

theorem projective_full_unit_boundary31 (hP : ∀ i : ℤ, Module.Projective R (P.term i).M) :
    ∃ y : Limit k P P (-1),
      differential k P P (-1) y = (thetaCycle k (A:=P) (B:=P) (Chain.id P.cochain)).val := by
  let e := Chain.id P.cochain
  let x : cycles (stageComplex k P P 0) ((-1 : ℤ)+1) :=
    ⟨BoundedTheta.thetaChain k (A:=P) (B:=P) e, LinearMap.mem_ker.mpr (by
      change (stageComplex k P P 0).d 0 (BoundedTheta.thetaChain k (A:=P) (B:=P) e) = 0
      rw [stage_zero_d]
      exact (BoundedFirstY.thetaCycle k (A:=P) (B:=P) e).property)⟩
  exact projective_full_from_stage_boundary31 k P P (-1) 0 hP x

def projective_full_epsilon31 (hP : ∀ i : ℤ, Module.Projective R (P.term i).M) :
    Limit k P P (-1) := Classical.choose (projective_full_unit_boundary31 k P hP)

theorem projective_full_epsilon_d31 (hP : ∀ i : ℤ, Module.Projective R (P.term i).M) :
    differential k P P (-1) (projective_full_epsilon31 k P hP) =
      (thetaCycle k (A:=P) (B:=P) (Chain.id P.cochain)).val :=
  Classical.choose_spec (projective_full_unit_boundary31 k P hP)

#print axioms projective_full_from_stage_boundary31
#print axioms projective_full_unit_boundary31
#print axioms projective_full_epsilon_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom
end
