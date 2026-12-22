import HigherReconstruction.OddRoofSquareLink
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


/- Exterior keys are kept in the fixed label order. The new interpretation
of the special slot is the dual to u itself, not the logarithmic dual. -/
def up (k I : Type) [Field k] (s : ℤ) : La k I := mon s 1

omit [Fintype I] [DecidableEq I] in
theorem up_zero (k I : Type) [Field k] : up k I 0 = 1 := rfl

omit [Fintype I] [DecidableEq I] in
theorem up_add (k I : Type) [Field k] (a b : ℤ) :
    up k I (a+b) = up k I a * up k I b := by
  rw [up,up,up,Weight.monomial_prod,one_mul]

def rebase (k I : Type) [Field k] [DecidableEq I] : LP k I →ₗ[k] LP k I where
  toFun f s := up k I (eta s) * f s
  map_add' f g := funext fun s => mul_add (up k I (eta s)) (f s) (g s)
  map_smul' c f := funext fun s => mul_smul_comm c (up k I (eta s)) (f s)

omit [Fintype I] in
theorem rebase_at (x : LP k I) (s : Finset (Option I)) :
    rebase k I x s = up k I (eta s) * x s := rfl

omit [Fintype I] in
theorem rebase_injective (k I : Type) [Field k] [DecidableEq I] :
    Function.Injective (rebase k I) := by
  intro x y h
  funext s
  have e := congrArg (fun t => up k I (-eta s) * t) (congrFun h s)
  dsimp only at e
  rwa [rebase_at,rebase_at,← mul_assoc,← mul_assoc,← up_add,neg_add_cancel,
       up_zero,one_mul,one_mul] at e

omit [Fintype I] in
theorem rebase_wedge (o : Labels I) (x y : LP k I) :
    rebase k I (wedgeL o x y) = wedgeL o (rebase k I x) (rebase k I y) := by
  funext s
  rw [rebase_at,Weight.wedge_apply,Weight.wedge_apply,Series.wedge,Series.wedge,
      Finset.mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [rebase_at,rebase_at,← Weight.eta_split (mem_powerset.mp ha),up_add]
  ac_rfl

omit [Fintype I] in
theorem atom_blade (k : Type) [Field k] (j : Key I) :
    Cut.keyAtom j (1:k) =
      blade j.s (mon j.r (MvPowerSeries.monomial j.e (1:k))) := by
  rw [Plane.lifted]
  funext s
  change mon j.r (Plane.basis k j s) = _
  rw [Plane.basis,Weight.blade]
  split
  · rfl
  exact Finsupp.single_zero _

omit [Fintype I] in
theorem atom_rebase (k : Type) [Field k] (j : Key I) :
    rebase k I (Cut.keyAtom j (1:k)) = Cut.keyAtom (rise j (eta j.s)) (1:k) := by
  rw [atom_blade,atom_blade]
  funext s
  rw [rebase_at,rise,Weight.blade,Weight.blade]
  dsimp only
  split
  · rename_i h
    rw [← h,up,Weight.monomial_prod,one_mul,add_comm]
  rw [mul_zero]

#print axioms up_zero
#print axioms up_add
#print axioms rebase_at
#print axioms rebase_injective
#print axioms rebase_wedge
#print axioms atom_blade
#print axioms atom_rebase
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
