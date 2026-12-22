import HigherReconstruction.DiagonalNormalFaceTest
import HigherReconstruction.DiagonalNormalPull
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
variable {I : Type} [Fintype I]

abbrev WordArray (N : Bimodule P Y) (d : ℤ) := ∀ n, wordFunction N n d
abbrev CellArray (N : Bimodule P Y) (I : Type) [Fintype I] (d : ℤ) :=
  ∀ n, cellFunction N I n d

def readLarge (N : Bimodule P Y) (d : ℤ) : 
    (normalized P).Co N d ≃ₗ[k] WordArray N d :=
  LinearEquiv.piCongrRight (fun n => words N n d)

theorem readLarge_at {N : Bimodule P Y} (f : (normalized P).Co N d)
    (n : ℕ) (w : Word k A n) :
    (readLarge N d f n).val w = (f n).val (outer 1 w 1) := rfl

theorem readLarge_symm {N : Bimodule P Y} (w : WordArray N d) (n : ℕ) :
    ((readLarge N d).symm w n).val = pad N d (w n).val := by
  refine (largeFrame P n).hom_ext (Complex.atLength ((readLarge N d).symm w) n)
    (word_extension (w n).property) fun v => ?_
  have a : (largeFrame P n).Formula d N (pad N d (w n).val) (w n).val :=
    large_formula N d (w n).val
  rw [a.unit]
  change ((readLarge N d).symm w n).val (outer 1 v 1) = _
  rw [← readLarge_at,LinearEquiv.apply_symm_apply]

theorem closed_words (w : WordArray (regular P) d) :
    (readLarge _ _).symm w ∈ LinearMap.ker ((normalized P).differential (regular P) (rfl : d+1=d+1)) ↔
      ∀ n (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A),
        (∀ i, v i ∈ P.G (e i)) → faceTest d (w n).val e v = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h n
    apply (closed_iff_faceTest (w n).property).mp
    apply LinearMap.ext
    intro x
    have he := congrArg (fun f : (normalized P).Co (regular P) (d+1) => 
      (f (n+1)).val x) h
    change parity k (d+1) • ((readLarge _ _).symm w n).val (delta P.sign n x) = 0 at he
    rw [readLarge_symm,smul_eq_zero] at he
    exact he.resolve_left (zpow_ne_zero _ (by simp : (-1:k) ≠ 0))
  · intro h
    apply Complex.ext
    intro n x
    cases n with
    | zero => rfl
    | succ n =>
      change parity k (d+1) • ((readLarge _ _).symm w n).val (delta P.sign n x) = (0:A)
      rw [readLarge_symm]
      have e := closed_of_faceTest (w n).property (h n)
      exact (congrArg (fun y : A => parity k (d+1) • y) (LinearMap.congr_fun e x)).trans (smul_zero _)

variable [DecidableEq I] [CharZero k]

def readSmall (N : Bimodule (evenBar k I) Y) (d : ℤ) :
    (dividedComplex k I).Co N d ≃ₗ[k] CellArray N I d :=
  LinearEquiv.piCongrRight fun n => cells N I n d

theorem readSmall_at {N : Bimodule (evenBar k I) Y} (f : (dividedComplex k I).Co N d)
    (n : ℕ) (m : Cell I n) :
    (readSmall N d f n).val m = (f n).val (single m 1 1) := rfl

theorem comparison_at {N : Bimodule (evenBar k I) Y} 
    (f : (normalized (evenBar k I)).Co N d) (n : ℕ) (m : Cell I n) :
    (readSmall N d ((comparison k I).pull N d f) n).val m =
      (readLarge N d f n).val (divided m.word (axis k)) := by
  rw [readSmall_at,Complex.Arrow.pull_at,readLarge_at]
  change (f n).val (shuffle k I n (single m 1 1)) = _
  rw [shuffle,compare_single]

#print axioms readLarge
#print axioms readLarge_symm
#print axioms closed_words
#print axioms readSmall
#print axioms comparison_at
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
