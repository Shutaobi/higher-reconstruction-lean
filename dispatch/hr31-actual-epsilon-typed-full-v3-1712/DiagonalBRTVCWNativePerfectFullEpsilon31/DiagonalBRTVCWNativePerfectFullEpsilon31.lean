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
open DiagonalClasses (H cycles cls_eq exacts onCycles)
open DiagonalEnriched (boundary_at)
open BoundedSingularStageComplex (stageComplex firstIngress)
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

theorem nativePerfect_full_unit_boundary31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (A : BoundedCoh R) (hA : nativePerfectK31 R A) :
    ∃ y : Limit k A A (-1),
      differential k A A (-1) y = (thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain)).val := by
  obtain ⟨t,ht⟩ := nativePerfect_omega_eventual_H31 k R hCW A A hA (-1)
  have ht0 : 0 ≤ t := Nat.zero_le t
  let x : cycles (stageComplex k A A 0) 0 :=
    onCycles (firstIngress k A A) 0 (BoundedFirstY.thetaCycle k (A:=A) (B:=A) (Chain.id A.cochain))
  let z := onCycles (riseChain31 k A A ht0) 0 x
  letI : Subsingleton (H (stageComplex k A A t) 0) := ht t (Nat.le_refl t)
  have hz := (cls_eq z 0).1 (Subsingleton.elim _ _)
  change z.val - 0 ∈ DiagonalEnriched.boundaries (stageComplex k A A t) 0 at hz
  rw [sub_zero] at hz
  obtain ⟨b,hb⟩ := (boundary_at (D:=stageComplex k A A t) (n:=(-1)) z.val).1 hz
  refine ⟨j k A A (-1) t b, ?_⟩
  rw [differential_j, hb]
  exact j_rise31 k A A 0 ht0 x.val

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
