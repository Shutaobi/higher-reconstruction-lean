import HigherReconstruction.DiagonalNormalKeyAtom
import HigherReconstruction.OddRoofPolyFinite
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

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

open Small HigherReconstruction.DiagonalTower
namespace Cut
variable {α : ℤ} {s : Set ℤ}

open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal

open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cutEquiv)
variable (B : Palette k I) (z : Labels I) (W : ℕ) (U : ℤ → Poly k I → Arrays B)

open HigherReconstruction.OddRoof
open scoped Classical
variable {p r : ℤ} {x : Poly k I}

abbrev KeysAt (I : Type) [DecidableEq I] (W : ℕ) (p r : ℤ) :=
  {j : Weight.Key I // Weight.Fits p (fun i => Weight.wt W i = r) j}

def splitAtom (x : Poly k I) (i : KeysAt I W p r) : Poly k I :=
  keyAtom i.val (Weight.entry i.val x)

omit [Fintype I] [CharZero k] in
theorem splitAtom_mem (i : KeysAt I W p r) :
    splitAtom W x i ∈ Weight.space k I W p r :=
  keyAtom_mem W _ _ i.property.1 (le_of_eq (Eq.symm i.property.2))

omit [Fintype I] [CharZero k] in
theorem splitAtom_finite (q : Finset (KeysAt I W p r)) :
    ∑ i ∈ q, splitAtom W x i ∈ Weight.space k I W p r :=
  Submodule.sum_mem _ (fun i _ => splitAtom_mem W i)

omit [Fintype I] [CharZero k] in
theorem splitAtom_head [Fintype (KeysAt I W p r)] (i : KeysAt I W p r) :
    Weight.entry i.val (∑ j : KeysAt I W p r, splitAtom W x j) = Weight.entry i.val x := by
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [splitAtom,entry_keyAtom,if_pos rfl]
  · intro j _ e
    rw [splitAtom,entry_keyAtom,if_neg (show i.val ≠ j.val from fun h => e (Subtype.ext h.symm))]

omit [Fintype I] [CharZero k] in
theorem splitAtom_step [Fintype (KeysAt I W p r)] (hx : x ∈ Weight.space k I W p r) :
    x - (∑ j : KeysAt I W p r, splitAtom W x j) ∈ Weight.space k I W p (r+1) := by
  have h := (Weight.space k I W p r).sub_mem hx (splitAtom_finite W (x:=x) Finset.univ)
  apply (Weight.low_iff h).mpr
  intro j hj
  by_cases e : Weight.Fits p (fun i => Weight.wt W i = r) j
  · rw [map_sub,splitAtom_head W (x:=x) ⟨j,e⟩,sub_self]
  apply h
  intro h'
  have hle : r ≤ Weight.wt W j := h'.2
  exact e ⟨h'.1,by omega⟩

#print axioms splitAtom_mem
#print axioms splitAtom_finite
#print axioms splitAtom_head
#print axioms splitAtom_step

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
