import HigherReconstruction.DiagonalNormalWitness
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open Small
open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.DiagonalClasses
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

namespace Complex
variable {C T : Complex P} {N : Bimodule P Y}

omit [CharZero k] in
theorem no_boundary (zero : ∀ d x, (C.total N).d d x=0)
    (eq : e+1=d) (x : C.Co N e) : C.differential N eq x = 0 := by
  subst d;exact zero e x

omit [CharZero k] in
theorem Arrow.pull_back (a : Arrow C T) (zero : ∀ d x, (C.total N).d d x=0)
    (x : C.Co N d) :
    a.pull N d (a.inverse.back.pull N d x) = x := by
  have h := a.inverse.left.closed_eq (sub_add_cancel d 1) (rfl : d+1=d+1) 
    (f:=x) (no_boundary zero rfl x)
  rw [no_boundary zero] at h
  exact sub_eq_zero.mp h

omit [CharZero k] in
theorem Arrow.pull_at_zero (a : Arrow C T) {x : T.Co N d} (hx : x n = 0) :
    a.pull N d x n = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  rw [Arrow.pull_at,hx]
  rfl

#print axioms Arrow.pull_back
end Complex

theorem supported_class (x : H (ordinaryHH k I) d) (s : Set ℕ) :
    (∀ n, n ∉ s → coordinates k I d x n = 0) ↔
      ∃ z : cycles (ordinaryHH k I) d, cls (ordinaryHH k I) d z = x ∧
        ∀ n, n ∉ s → readLarge (regular (evenBar k I)) d z.val n = 0 := by
  constructor
  · intro hs
    let N := regular (evenBar k I)
    let F := comparison k I
    let a := coordinates k I d x
    let g := (readSmall N d).symm a
    let y : cycles (dividedHH k I) d := ⟨g,silent k I d g⟩
    let z := onCycles (F.inverse.back.asChain N) d y
    refine ⟨z,?_,?_⟩
    · apply (coordinates k I d).injective
      have eq : F.pull N d z.val = g := F.pull_back (silent k I) g
      funext n
      apply Subtype.ext
      funext m
      rw [coordinates_cls,← comparison_at]
      change (readSmall N d (F.pull N d z.val) n).val m = (a n).val m
      rw [eq]
      dsimp only [g]
      rw [LinearEquiv.apply_symm_apply]
    · intro n hn
      have eq : g n = 0 := by
        apply (cells N I n d).injective
        rw [map_zero]
        change readSmall N d ((readSmall N d).symm a) n = 0
        rw [LinearEquiv.apply_symm_apply]
        exact hs n hn
      have h : F.inverse.back.pull N d g n = 0 := F.inverse.back.pull_at_zero eq
      change words N n d (F.inverse.back.pull N d g n) = 0
      rw [h,map_zero]
  · rintro ⟨z,rfl,h⟩;exact coordinates_support z s h

#print axioms supported_class
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
