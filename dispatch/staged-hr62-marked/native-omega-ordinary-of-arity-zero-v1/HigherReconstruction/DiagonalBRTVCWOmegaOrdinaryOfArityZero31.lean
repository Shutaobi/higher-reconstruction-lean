import HigherReconstruction.DiagonalBRTVCWOmegaArityTopClosed31
import HigherReconstruction.DiagonalBRTVCWOmegaOrdinarySubmodule31

/-! If a cochain and its actual total differential are supported in
arity zero, its arity-zero restriction is an ordinary R-linear cochain.
The arity-one equation is exactly the original exterior commutator. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31

open BoundedSingularStage (Carrier)
open BoundedSingularStageComplex (stageDifferential)
open BoundedSingularInternal (internalStage)
open BoundedSingularExterior (exteriorStage)
open OmegaOrdinaryIngress31 (ordinarySub31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem ordinary_of_zero_arity_total31 (q : ℤ) (t : ℕ) (a : Carrier k A B t q)
    (hs : aboveZero31 k a 0)
    (hd : aboveZero31 k (stageDifferential k (A:=A) (B:=B) q t a) 0) :
    a ∈ ordinarySub31 k A B q t := by
  refine ⟨fun p i => hs (p+1) (Nat.zero_lt_succ p) i, ?_⟩
  change exteriorStage k (A:=A) (B:=B) q t a = 0
  funext p i
  cases p with
  | zero => rfl
  | succ p =>
    by_cases he : p = 0
    · subst p
      have hi := internal_zero_at_arity31 k q 1 t a (hs 1 (Nat.zero_lt_succ 0)) i
      have hh := hd 1 (Nat.zero_lt_succ 0) i
      change internalStage k (A:=A) (B:=B) q t a 1 i +
        exteriorStage k (A:=A) (B:=B) q t a 1 i = 0 at hh
      rwa [hi, zero_add] at hh
    · have hp : 0 < p := Nat.pos_of_ne_zero he
      rw [exteriorStage, hs p hp i, map_zero, LinearMap.comp_zero, smul_zero]

#print axioms ordinary_of_zero_arity_total31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31
end
