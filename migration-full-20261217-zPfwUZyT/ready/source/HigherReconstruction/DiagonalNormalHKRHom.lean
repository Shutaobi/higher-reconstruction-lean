import HigherReconstruction.DiagonalNormalSilent
import HigherReconstruction.DiagonalNormalRead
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
open HigherReconstruction.DiagonalTower HigherReconstruction.DiagonalClasses
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

abbrev ordinaryHH (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :=
  (normalized (evenBar k I)).total (regular (evenBar k I))

abbrev dividedHH (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :=
  (dividedComplex k I).total (regular (evenBar k I))

/-- Actual graded vector-space HKR comparison by restriction to divided
words; target at length n is the full product over cells, not its dual
with finite arity support. -/
def coordinates (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (d : ℤ) :
    H (ordinaryHH k I) d ≃ₗ[k] CellArray (regular (evenBar k I)) I d :=
  ((comparison k I).restrictH (regular (evenBar k I)) d).trans
    ((Complex.trivialH (dividedHH k I) (silent k I) d).trans 
      (readSmall (regular (evenBar k I)) d))

theorem coordinates_cls (x : cycles (ordinaryHH k I) d) (n : ℕ) (m : Cell I n) :
    (coordinates k I d (cls (ordinaryHH k I) d x) n).val m =
      (readLarge (regular (evenBar k I)) d x.val n).val (divided m.word (axis k)) := by
  unfold coordinates
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    Complex.Arrow.restrictH_cls,Complex.trivialH_cls]
  exact comparison_at (N:=regular (evenBar k I)) (d:=d) x.val n m

/-- The actual representative of a normalized Hom cocycle. -/
def representative (w : WordArray (regular P) d)
    (h : ∀ n (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A),
      (∀ i, v i ∈ P.G (e i)) → faceTest d (w n).val e v = 0) :
    cycles ((normalized P).total (regular P)) d :=
  ⟨(readLarge (regular P) d).symm w,(closed_words w).mpr h⟩

theorem coordinates_word (w : WordArray (regular (evenBar k I)) d)
    (h : ∀ n (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I),
      (∀ i, v i ∈ (evenBar k I).G (e i)) → faceTest d (w n).val e v = 0)
    (n : ℕ) (m : Cell I n) :
    (coordinates k I d (cls (ordinaryHH k I) d (representative w h)) n).val m =
      (w n).val (divided m.word (axis k)) := by
  rw [coordinates_cls]
  change (readLarge (regular (evenBar k I)) d ((readLarge _ _).symm w) n).val _ = _
  rw [LinearEquiv.apply_symm_apply]

#print axioms coordinates
#print axioms coordinates_cls
#print axioms representative
#print axioms coordinates_word
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
