import HigherReconstruction.DiagonalNormalTaylorTransport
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

/-- Restrict to the actual keys of homogeneous Lie degree p and
weight at least r. No summation over Laurent exponents is involved. -/
def upperSlice (p r : ℤ) : Poly k I →ₗ[k] Weight.space k I W p r where
  toFun x := (Weight.coordinates k p (fun j : Weight.Key I => r ≤ Weight.wt W j)).symm
    (fun j => Weight.entry j.val x)
  map_add' x y := by
    apply (Weight.coordinates k p (fun j : Weight.Key I => r ≤ Weight.wt W j)).injective
    rw [map_add,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact funext fun j => map_add (Weight.entry j.val) x y
  map_smul' c x := by
    apply (Weight.coordinates k p (fun j : Weight.Key I => r ≤ Weight.wt W j)).injective
    simp only [RingHom.id_apply,map_smul,LinearEquiv.apply_symm_apply]
    exact funext fun j => map_smul (Weight.entry j.val) c x

omit [CharZero k] [Fintype I] in
theorem upperSlice_mem {p r : ℤ} (x : Weight.space k I W p r) :
    upperSlice W p r x.val = x :=
  (Weight.coordinates k p (fun j : Weight.Key I => r ≤ Weight.wt W j)).symm_apply_apply x

omit [CharZero k] [Fintype I] in
theorem upperSlice_entry {p r : ℤ} (x : Poly k I) (j : Weight.Key I)
    (hj : Weight.Fits p (fun i => r ≤ Weight.wt W i) j) :
    Weight.entry j (upperSlice W p r x).val = Weight.entry j x :=
  congrFun ((Weight.coordinates k p (fun i : Weight.Key I => r ≤ Weight.wt W i)).apply_symm_apply
    (fun i => Weight.entry i.val x)) ⟨j,hj⟩

/-- Equality of underlying polynomials already forces equality of
the whole divided-cell arrays, independent of any tail witnesses. -/
theorem rows_share {W' : ℕ} {r' : ℤ} (x : Weight.space k I W (d-1) r)
    (y : Weight.space k I W' (d-1) r') (e : x.val = y.val) (a : ℤ) :
    (cutEquiv z W r d x a).val = (cutEquiv z W' r' d y a).val := by
  rw [Weight.CellLink.cut_read,Weight.CellLink.cut_read]
  funext n
  apply Subtype.ext
  funext m
  change Weight.CellLink.synth z _ (Weight.CellLink.component z d a x.val m) =
    Weight.CellLink.synth z _ (Weight.CellLink.component z d a y.val m)
  rw [e]

#print axioms upperSlice_mem
#print axioms upperSlice_entry
#print axioms rows_share

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
