import HigherReconstruction.DiagonalBRTVCWOmegaOrdinarySubmodule31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularLocalComplex31

/-! The ordinary Hom inside the real normalized bar Hom, on the same
objects and each actual Ω-stage. Use the verified mixed relation to
see that the equivariant zero-arity rows form a subcomplex. The
resulting canonical inclusion is a literal chain map. Quasi-status
for a projective source is a separate bar-augmentation result. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaOrdinaryIngress31
open DiagonalTower (Cochain Chain)
open BoundedSingularStage (Carrier)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularInternal (internalStage internalLinear)
open BoundedSingularExterior (exteriorStage)
open BoundedSingularMixed (mixed_stage_square)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem internal_pos_zero31 (q : ℤ) (t : ℕ) (a : Carrier k A B t q)
    (ha : ∀ (p : ℕ) (i : ℤ), a (p+1) i = 0) :
    ∀ (p : ℕ) (i : ℤ), internalStage k (A:=A) (B:=B) q t a (p+1) i = 0 := by
  intro p i
  rw [internalStage, ha p i, ha p (i+1), LinearMap.comp_zero, LinearMap.zero_comp,
    LinearMap.comp_zero, smul_zero, sub_zero]

theorem ordinarySub_d_closed31 (q : ℤ) (t : ℕ) (a : Carrier k A B t q)
    (ha : a ∈ ordinarySub31 k A B q t) :
    (stageComplex k A B t).d q a ∈ ordinarySub31 k A B (q+1) t := by
  have hs : ∀ (p : ℕ) (i : ℤ), a (p+1) i = 0 := ha.1
  have he : exteriorStage k (A:=A) (B:=B) q t a = 0 := ha.2
  change internalStage k (A:=A) (B:=B) q t a + exteriorStage k (A:=A) (B:=B) q t a ∈ _
  rw [he, add_zero]
  refine ⟨internal_pos_zero31 k q t a hs, ?_⟩
  change exteriorStage k (A:=A) (B:=B) (q+1) t (internalStage k (A:=A) (B:=B) q t a) = 0
  have hmix := mixed_stage_square k (A:=A) (B:=B) q t a
  change exteriorStage k (A:=A) (B:=B) (q+1) t (internalStage k (A:=A) (B:=B) q t a) +
    internalLinear k (A:=A) (B:=B) (q+1) t (exteriorStage k (A:=A) (B:=B) q t a) = 0 at hmix
  rwa [he, map_zero, add_zero] at hmix

def ordinaryCochain31 (A B : BoundedCoh R) (t : ℕ) : Cochain.{u,u} k where
  X q := ordinarySub31 k A B q t
  d q := (((stageComplex k A B t).d q).comp (ordinarySub31 k A B q t).subtype).codRestrict
    (ordinarySub31 k A B (q+1) t) (fun a => ordinarySub_d_closed31 k q t a.val a.property)
  dd q a := Subtype.ext ((stageComplex k A B t).dd q a.val)

def barIngress31 (A B : BoundedCoh R) (t : ℕ) :
    Chain (ordinaryCochain31 k A B t) (stageComplex k A B t) where
  app q := (ordinarySub31 k A B q t).subtype
  comm _ _ := rfl

theorem barIngress_actual_entry31 (t : ℕ) (q : ℤ)
    (a : (ordinaryCochain31 k A B t).X q) :
    ((barIngress31 k A B t).app q a) 0 = a.val 0 := rfl

#print axioms ordinarySub_d_closed31
#print axioms ordinaryCochain31
#print axioms barIngress31
#print axioms barIngress_actual_entry31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaOrdinaryIngress31
end
