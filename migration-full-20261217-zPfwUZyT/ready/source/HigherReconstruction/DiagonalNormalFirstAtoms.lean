import HigherReconstruction.DiagonalNormalFirstSum
import HigherReconstruction.DiagonalNormalAtomDetect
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
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cut_scalar scalarIn)
variable {M : ℕ} (hM : 3 < M) (f : MvPowerSeries I k)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open CF.Array

open Weight.CellLink (joint joint_eq basisKey component orient key vector)

variable (hW : 1 < W)
    (add : ∀ p (x y : Poly k I), x ∈ Weight.space k I W p 1 → y ∈ Weight.space k I W p 1 →
      U p (x+y) = U p x + U p y)
    (filtered : ∀ {r p : ℤ} {x : Poly k I}, 1≤r → x ∈ Weight.space k I W p r →
      U p x ∈ tail B .even W r p)
    (atoms : ∀ p (j : Weight.Key I) (t : k), Weight.deg j.s j.r = p →
      1 ≤ Weight.wt W j → U p (keyAtom j t) = actualFirst B z W p (keyAtom j t))

include hW add filtered atoms

theorem actual_first_atoms (p : ℤ) (x : Poly k I) (hx : x ∈ Weight.space k I W p 1) :
    U p x = actualFirst B z W p x := by
  apply sub_eq_zero.mp
  refine vanishes_on_keys B W .even p p (fun y => U p y - actualFirst B z W p y)
    hW ?_ ?_ ?_ x hx
  · intro y v hy hv
    simp only [add p y v hy hv,map_add]
    abel
  · intro r y hr hy
    exact Submodule.sub_mem _ (filtered hr hy) ((actualFirst_quasi B z W).closed hr hy).1
  · intro j t hj hw
    exact sub_eq_zero.mpr (atoms p j t hj hw)

theorem actual_tailQuasi_atoms : TailQuasi B W U := by
  apply actual_tailQuasi_one B z W U
  intro d x
  exact (actual_first_atoms B z W U hW add filtered atoms (d-1) x.val x.property).trans
    (actualFirst_at B z W le_rfl x)

theorem actual_scalar_atoms (h : 3 < W) :
    U 1 (scalarIn h f hf).val =
      HigherReconstruction.Characteristic.Unfold.lift false B.g B.g 1 (CF.firstRow B f) :=
  (actual_first_atoms B z W U hW add filtered atoms 1 _ (scalarIn h f hf).property).trans
    (actualFirst_scalar B z h f hf)

#print axioms actual_first_atoms
#print axioms actual_tailQuasi_atoms
#print axioms actual_scalar_atoms

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
