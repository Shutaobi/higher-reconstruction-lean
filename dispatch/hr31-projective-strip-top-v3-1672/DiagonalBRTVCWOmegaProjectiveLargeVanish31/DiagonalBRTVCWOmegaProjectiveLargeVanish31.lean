import HigherReconstruction.DiagonalBRTVCWOmegaStripTopArity31
import HigherReconstruction.DiagonalBRTVCWOmegaStalkAritySupport31
import HigherReconstruction.DiagonalCohomology

/-! On the same fixed-stage Yoneda complex, bounded projective source
and sufficiently late stalk target give actual vanishing, not merely
ordinary target support. Strip positive arities by exact boundaries
until the original arity-zero row is forced to vanish. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31

open DiagonalClasses (H cycles cls_eq)
open DiagonalEnriched (boundary_at)
open BoundedSingularStage (Carrier)
open BoundedSingularStageComplex (stageComplex stageDifferential)
open StalkBounded (object)
open OmegaAritySupport31 (arityCeil31 omegaStalk_above_arity31 omegaStalk_arity_zero_vanish31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem strip_to_arity_zero31 (q : ℤ) (t : ℕ)
    (hP : ∀ i : ℤ, Module.Projective R (A.term i).M) :
    ∀ (n : ℕ) (a : Carrier k A B t (q+1)),
      (stageComplex k A B t).d (q+1) a = 0 → aboveZero31 k a n →
      ∃ y : Carrier k A B t q, aboveZero31 k (a - stageDifferential k (A:=A) (B:=B) q t y) 0 := by
  intro n
  induction n with
  | zero =>
    intro a _ hs
    refine ⟨0, ?_⟩
    simpa only [map_zero, sub_zero] using hs
  | succ n ih =>
    intro a ha hs
    obtain ⟨y,hy⟩ := strip_top_arity31 k q n t a hP ha hs
    have h' : (stageComplex k A B t).d (q+1) (a - stageDifferential k (A:=A) (B:=B) q t y) = 0 := by
      have hdd : (stageComplex k A B t).d (q+1) (stageDifferential k (A:=A) (B:=B) q t y) = 0 :=
        (stageComplex k A B t).dd q y
      rw [map_sub, ha, hdd, sub_zero]
    obtain ⟨z,hz⟩ := ih (a - stageDifferential k (A:=A) (B:=B) q t y) h' hy
    refine ⟨y+z, ?_⟩
    simpa only [map_add, sub_sub] using hz

theorem projective_omega_large_boundary31 (A : BoundedCoh R) (T : Coh R)
    (q : ℤ) (t : ℕ) (hP : ∀ i : ℤ, Module.Projective R (A.term i).M)
    (hl : -(t : ℤ) - (q+1) < A.lower)
    (a : Carrier k A (object T) t (q+1)) (hd : (stageComplex k A (object T) t).d (q+1) a = 0) :
    ∃ z : Carrier k A (object T) t q, (stageComplex k A (object T) t).d q z = a := by
  have hs : aboveZero31 k a (arityCeil31 A (q+1) t) :=
    fun p hp i => omegaStalk_above_arity31 k A T (q+1) p t hp a i
  obtain ⟨y,hy⟩ := strip_to_arity_zero31 k q t hP (arityCeil31 A (q+1) t) a hd hs
  have hzero : a - stageDifferential k (A:=A) (B:=object T) q t y = 0 := by
    funext p i
    cases p with
    | zero =>
      exact omegaStalk_arity_zero_vanish31 k A T (q+1) t hl
        (a - stageDifferential k (A:=A) (B:=object T) q t y) i
    | succ p => exact hy (p+1) (Nat.zero_lt_succ p) i
  exact ⟨y,(sub_eq_zero.mp hzero).symm⟩

theorem projective_omega_large_H31 (A : BoundedCoh R) (T : Coh R) (q : ℤ) (t : ℕ)
    (hP : ∀ i : ℤ, Module.Projective R (A.term i).M) (hl : -(t : ℤ) - (q+1) < A.lower) :
    Subsingleton (H (stageComplex k A (object T) t) (q+1)) := by
  let D := stageComplex k A (object T) t
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective (DiagonalClasses.exacts D (q+1)) x
  obtain ⟨b,rfl⟩ := Submodule.mkQ_surjective (DiagonalClasses.exacts D (q+1)) y
  apply (cls_eq a b).2
  have ha : D.d (q+1) a.val = 0 := a.property
  have hb : D.d (q+1) b.val = 0 := b.property
  have hz : D.d (q+1) (a.val-b.val) = 0 := by rw [map_sub, ha, hb, sub_zero]
  exact (boundary_at (D:=D) (n:=q) (a.val-b.val)).2
    (projective_omega_large_boundary31 k A T q t hP hl (a.val-b.val) hz)

#print axioms strip_to_arity_zero31
#print axioms projective_omega_large_boundary31
#print axioms projective_omega_large_H31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31
end
