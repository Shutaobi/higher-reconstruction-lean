import HigherReconstruction.DiagonalBRTVCWOmegaProjectiveFullEpsilon31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31
import HigherReconstruction.DiagonalCohomology

/-! The actual singular Yoneda colimit contracts each native perfect
object once the genuine first-derived comparison is supplied. The
external input is precisely the invariance of the actual fixed Ω-stage
Yoneda H under isomorphism for the canonical first localization,
as in Chen--Wang Prop.7.3 / Remark 7.4(1) at E=k, Λ=R. It makes no
claim about a marked quotient comparison or any chosen perfect ε. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom

open CategoryTheory BoundedCoh
open DiagonalTower (Chain)
open DiagonalClasses (H cycles cls cls_eq exacts onCycles)
open DiagonalEnriched (boundary_at)
open BoundedSingularStageComplex (stageComplex stage_zero_d)
open OmegaArityStrip31 (bounded_projective_omega_large_boundary31)
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

def CW73FirstDerivedHomInvariant31 : Prop :=
  ∀ (A B : BoundedCoh R), Nonempty ((qAc R).obj A ≅ (qAc R).obj B) →
    ∀ (T : BoundedCoh R) (t : ℕ) (q : ℤ),
      Nonempty (H (stageComplex k A T t) q ≃ₗ[k] H (stageComplex k B T t) q)

private theorem bounded_projective_omega_large_H31 (A B : BoundedCoh R) (q : ℤ) (t : ℕ)
    (hP : ∀ i : ℤ, Module.Projective R (A.term i).M)
    (hl : B.upper < A.lower + (q+1) + (t : ℤ)) :
    Subsingleton (H (stageComplex k A B t) (q+1)) := by
  let D := stageComplex k A B t
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := (exacts D (q+1)).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (exacts D (q+1)).mkQ_surjective y
  apply (cls_eq a b).2
  have ha : D.d (q+1) a.val = 0 := a.property
  have hb : D.d (q+1) b.val = 0 := b.property
  have hz : D.d (q+1) (a.val-b.val) = 0 := by rw [map_sub, ha, hb, sub_zero]
  exact (boundary_at (D:=D) (n:=q) (a.val-b.val)).2
    (bounded_projective_omega_large_boundary31 k A B q t hP hl (a.val-b.val) hz)

theorem nativePerfect_omega_eventual_H31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (A B : BoundedCoh R) (hA : nativePerfectK31 R A) (q : ℤ) :
    ∃ m : ℕ, ∀ t ≥ m, Subsingleton (H (stageComplex k A B t) (q+1)) := by
  obtain ⟨P,hP,e⟩ := hA
  let m := (B.upper-P.lower-(q+1)+1).toNat
  refine ⟨m, ?_⟩
  intro t ht
  have hl : B.upper < P.lower + (q+1) + (t : ℤ) := by
    dsimp only [m] at ht
    omega
  letI : Subsingleton (H (stageComplex k P B t) (q+1)) :=
    bounded_projective_omega_large_H31 k R P B q t hP hl
  obtain ⟨l⟩ := hCW P A e B t (q+1)
  exact ⟨fun x y => l.symm.injective (Subsingleton.elim _ _)⟩

private theorem full_boundary_of_eventual_group31 (A B : BoundedCoh R) (q : ℤ)
    {s t : ℕ} (hst : s ≤ t) (x : cycles (stageComplex k A B s) (q+1))
    (hzero : Subsingleton (H (stageComplex k A B t) (q+1))) :
    ∃ b : Limit k A B q, differential k A B q b = j k A B (q+1) s x.val := by
  let D := stageComplex k A B t
  let z : cycles D (q+1) := onCycles (riseChain31 k A B hst) (q+1) x
  letI : Subsingleton (H D (q+1)) := hzero
  have hc : cls D (q+1) z = cls D (q+1) 0 := Subsingleton.elim _ _
  have hb := (cls_eq z 0).1 hc
  change z.val - 0 ∈ DiagonalEnriched.boundaries D (q+1) at hb
  rw [sub_zero] at hb
  obtain ⟨w,hw⟩ := (boundary_at (D:=D) (n:=q) z.val).1 hb
  have hread : z.val = rise k A B (q+1) s t hst x.val := rfl
  refine ⟨j k A B q t w, ?_⟩
  have hj : differential k A B q (j k A B q t w) = j k A B (q+1) t (D.d q w) :=
    differential_j k A B q t w
  exact hj.trans ((congrArg (j k A B (q+1) t) (hw.trans hread)).trans (j_rise31 k A B (q+1) hst x.val))

theorem nativePerfect_full_unit_boundary31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (A : BoundedCoh R) (hA : nativePerfectK31 R A) :
    ∃ y : Limit k A A (-1),
      differential k A A (-1) y = (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)).val := by
  obtain ⟨t,ht⟩ := nativePerfect_omega_eventual_H31 k R hCW A A hA (-1)
  let e := Chain.id A.cochain
  let x : cycles (stageComplex k A A 0) ((-1 : ℤ)+1) :=
    ⟨BoundedTheta.thetaChain k (A:=A) (B:=A) e, LinearMap.mem_ker.mpr (by
      change (stageComplex k A A 0).d 0 (BoundedTheta.thetaChain k (A:=A) (B:=A) e) = 0
      rw [stage_zero_d]
      exact (BoundedFirstY.thetaCycle k (A:=A) (B:=A) e).property)⟩
  exact full_boundary_of_eventual_group31 k R A A (-1) (Nat.zero_le t) x (ht t (Nat.le_refl t))

def nativePerfect_full_epsilon31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (A : BoundedCoh R) (hA : nativePerfectK31 R A) : Limit k A A (-1) :=
  Classical.choose (nativePerfect_full_unit_boundary31 k R hCW A hA)

theorem nativePerfect_full_epsilon_d31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (A : BoundedCoh R) (hA : nativePerfectK31 R A) :
    differential k A A (-1) (nativePerfect_full_epsilon31 k R hCW A hA) =
      (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)).val :=
  Classical.choose_spec (nativePerfect_full_unit_boundary31 k R hCW A hA)

#print axioms CW73FirstDerivedHomInvariant31
#print axioms nativePerfect_omega_eventual_H31
#print axioms nativePerfect_full_unit_boundary31
#print axioms nativePerfect_full_epsilon_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularHom
end
