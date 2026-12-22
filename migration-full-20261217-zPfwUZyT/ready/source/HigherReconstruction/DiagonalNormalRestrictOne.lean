import HigherReconstruction.DiagonalNormalFaceTest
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
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]
  {N : Bimodule (evenBar k I) Y}

/-- Pullback is precomposition on the actual two-sided resolution;
the single-length form is convenient for evaluating individual operators. -/
def restrictOne (N : Bimodule (evenBar k I) Y) (d : ℤ) (n : ℕ) :
    wordFunction N n d →ₗ[k] cellFunction N I n d :=
  let pull : hom (large (evenBar k I) n) N d →ₗ[k] hom (little (evenBar k I) I n) N d := {
    toFun := fun f => ⟨f.val.comp (shuffle k I n),
      EMap.comp (show EMap _ N d f.val from f.property) (shuffle_degree k I n) (zero_add _)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  (getCells N I n d).comp (pull.comp (words N n d).symm.toLinearMap)

theorem restrictOne_at (f : wordFunction N n d) (m : Cell I n) :
    (restrictOne N d n f).val m = f.val (divided m.word (axis k)) := by
  let g := (words N n d).symm f
  change g.val (shuffle k I n (single m 1 1)) = _
  rw [shuffle,compare_single,← words_at]
  dsimp only [g]
  rw [LinearEquiv.apply_symm_apply]

#print axioms restrictOne
#print axioms restrictOne_at
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
