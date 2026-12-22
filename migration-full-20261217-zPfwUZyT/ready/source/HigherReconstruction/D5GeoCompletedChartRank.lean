import HigherReconstruction.D5GeoRanks
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Module.Torsion
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.LocalRing.Basic

/-! An algebraic replacement for a rank assumption on the pulled-back
bundle. The rank here is the *actual closed-fibre vector-space
dimension* of the projective column of a finite endomorphism algebra,
not a constant flag depending on whether an idempotent vanishes. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open IsLocalRing
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

section
variable {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

theorem nakayama (N : Submodule R M) (hN : N.FG) (h : N ≤ maximalIdeal R • N)
    (x : M) (hx : x ∈ N) : x = 0 := by
  obtain ⟨r,hr,H⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    (maximalIdeal R) N hN h
  have hu := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits r hr
  apply hu.smul_eq_zero.mp
  rw [sub_smul,one_smul,H x hx,sub_self]

def closedRank (R M : Type u) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] : ℕ :=
  Module.finrank (R ⧸ maximalIdeal R) (M ⧸ (maximalIdeal R • (⊤ : Submodule R M)))

theorem closedRank_zero [Module.Finite R M] :
    closedRank R M = 0 ↔ Subsingleton M := by
  let m := maximalIdeal R
  let F := M ⧸ (m • (⊤ : Submodule R M))
  letI := Ideal.Quotient.field (maximalIdeal R)
  letI := Module.Finite.of_restrictScalars_finite R (R ⧸ maximalIdeal R) F
  change Module.finrank (R ⧸ maximalIdeal R) F = 0 ↔ _
  rw [Module.finrank_zero_iff]
  constructor
  · intro h
    have le : (⊤ : Submodule R M) ≤ m • (⊤ : Submodule R M) := by
      intro x _
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact h.elim _ _
    have e (x : M) := nakayama (⊤ : Submodule R M) Module.Finite.fg_top le x trivial
    exact ⟨fun x y => (e x).trans (e y).symm⟩
  · intro h
    refine ⟨fun x y => ?_⟩
    obtain ⟨a,rfl⟩ := (m • (⊤ : Submodule R M)).mkQ_surjective x
    obtain ⟨b,rfl⟩ := (m • (⊤ : Submodule R M)).mkQ_surjective y
    rw [h.elim a b]
end

section
variable {R A T : Type u} [CommRing R] [IsLocalRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] [Ring T]
variable (R) in
abbrev projectiveColumn (p : A) := LinearMap.range (LinearMap.mulRight R p)

theorem killed_projector {t : R} (ht : t ∈ maximalIdeal R) (p y : A)
    (hp : p*p=p) (hy : t • y = p) : p = 0 := by
  let N := projectiveColumn R p
  have le : N ≤ maximalIdeal R • N := by
    intro x hx
    have he : x*p=x := by
      obtain ⟨z,rfl⟩ := hx
      change z*p*p=z*p
      rw [mul_assoc,hp]
    have hz : (x*y)*p ∈ N := ⟨x*y,rfl⟩
    have hm := Submodule.smul_mem_smul ht hz
    rwa [←smul_mul_assoc,←mul_smul_comm,hy,he,he] at hm
  have hfg : N.FG := Module.Finite.iff_fg.mp inferInstance
  exact nakayama N hfg le p ⟨p,hp⟩

theorem projectedRank_zero (p : A) :
    closedRank R (projectiveColumn R p) = 0 ↔ p = 0 := by
  rw [closedRank_zero]
  constructor
  · intro h
    have e := h.elim (⟨p,1,one_mul p⟩ : projectiveColumn R p) 0
    exact congrArg Subtype.val e
  · rintro rfl
    refine ⟨fun x y => Subtype.ext ?_⟩
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    change a*0=x.val at ha
    change b*0=y.val at hb
    rw [←ha,←hb,mul_zero,mul_zero]

def closedFiberRank {t : R} (ht : t ∈ maximalIdeal R) (r : A →+* T)
    (ker : ∀ x : A, r x = 0 ↔ ∃ y, t • y = x) :
    Summands.FiberRank r (PUnit.unit : PUnit.{u+1}) where
  rank p _ := closedRank R (projectiveColumn R p)
  clopen p _ := by
    by_cases h : closedRank R (projectiveColumn R p) = 0 <;> simp [h]
  detect p _ h := (projectedRank_zero (R:=R) p).mp (h PUnit.unit)
  fiber p hp hr := by
    obtain ⟨y,hy⟩ := (ker p).mp hr
    exact (projectedRank_zero (R:=R) p).mpr (killed_projector ht p y hp hy)
end

#print axioms closedRank_zero
#print axioms killed_projector
#print axioms closedFiberRank
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
