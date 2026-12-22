import HigherReconstruction.DiagonalNormalCutApi
import HigherReconstruction.OddRoofTails
import HigherReconstruction.OddRoofPolyBlock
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

/-- Every positive weight tail separately, including all arities of
the full normalized coefficients. The first map need not be supplied
on nonhomogeneous inputs as a globally linear operator. -/
structure TailQuasi (P : Palette k I) (W : ℕ)
    (U : ℤ → HigherReconstruction.ContactFormal.Series.Poly k I → Arrays P) : Prop where
  closed : ∀ {r p x}, 1≤r → x ∈ Weight.space k I W p r →
    U p x ∈ tail P .even W r p ∧ dAt P .even p (U p x) = 0
  lift : ∀ {r p y}, 1≤r → y ∈ tail P .even W r p → dAt P .even p y=0 →
    ∃ x ∈ Weight.space k I W p r, ∃ b ∈ tail P .even W r (p-1), 
      U p x + dAt P .even (p-1) b = y
  detect : ∀ {r p x b}, 1≤r → x ∈ Weight.space k I W p r → b ∈ tail P .even W r (p-1) →
    U p x = dAt P .even (p-1) b → x=0

#print axioms TailQuasi
end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
