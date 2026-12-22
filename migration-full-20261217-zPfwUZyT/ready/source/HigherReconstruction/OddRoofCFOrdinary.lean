import HigherReconstruction.OddRoofCFEta
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace CFSource

open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open Weight (Labels eta theta aboveCount belowCount χ wedgeL blade contractL dL Grade Colour)

variable {i j t : Key I} {X Y : LP k I} {A B : ℤ}


/-- μτ uses ordinary coordinates: xθ in degree 1, xu in degree 2,
dual θ symbols commuting in degree zero and the odd dual of u at the end.
Moving that last symbol from the key order gives exactly this sign. -/
def phase (k : Type) [Field k] (o : Labels I) (j : Key I) : k :=
  χ k (eta j.s * (aboveCount o none j.s : ℤ))

def body (k : Type) [Field k] (j : Key I) : LP k I :=
  blade (j.s.erase none)
    (mon (j.r + eta j.s) (MvPowerSeries.monomial j.e (1:k)))

def ordinary (k : Type) [Field k] (o : Labels I) (j : Key I) : LP k I :=
  phase k o j • (if none ∈ j.s then wedgeL o (body k j) (η k I) else body k j)

omit [Fintype I] in
theorem body_support (j : Key I) :
    j.s.erase none = j.s.eraseNone.map Function.Embedding.some := by
  ext x
  cases x <;> simp

omit [Fintype I] in
theorem ordinary_eq (k : Type) [Field k] (o : Labels I) (j : Key I) :
    ordinary k o j = rebase k I (Cut.keyAtom j (1:k)) := by
  rw [atom_rebase,atom_blade,ordinary,body,phase]
  dsimp only [rise]
  by_cases h : none ∈ j.s
  · rw [if_pos h,moved_eta o _ _ h,Weight.eta,if_pos h,one_mul,
      smul_smul,Weight.sign_square,one_smul]
  rw [if_neg h,erase_eq_of_notMem h,Weight.eta,if_neg h,zero_mul,
    show χ k 0 = 1 from if_pos rfl,one_smul]

omit [Fintype I] in
theorem ordinary_index (j : Key I) :
    2*(j.r + eta j.s) + Weight.theta j.s - eta j.s = deg j + 1 := by
  rw [Weight.theta,deg,Weight.deg]
  ring

omit [Fintype I] in
theorem nonnegative (j : Key I) (hj : 0 ≤ j.r) :
    0 ≤ j.r + eta j.s ∧ (none ∈ j.s → 1 ≤ j.r + eta j.s) := by
  unfold Weight.eta
  split <;> grind

omit [Fintype I] in
theorem ordinary_colour (k : Type) [Field k] (o : Labels I) (j : Key I) :
    Colour (deg j+1) (ordinary k o j) := by
  intro s hs
  rw [ordinary_eq,rebase_at] at hs
  apply (Sym.Power.Slice.Bar.Square.atom_grade k j).colour s
  intro h
  exact hs (by rw [h,mul_zero])

#print axioms body_support
#print axioms ordinary_eq
#print axioms ordinary_index
#print axioms nonnegative
#print axioms ordinary_colour
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
