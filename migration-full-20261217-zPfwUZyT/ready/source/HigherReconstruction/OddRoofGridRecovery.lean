import HigherReconstruction.OddRoofGridExtend
import HigherReconstruction.OddRoofGridAtoms
/-! Recovery holds on *every* positive atom tuple. A tuple outside
the word cutoff would have output above that cutoff by support; it
cannot contribute to this word. -/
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

variable [CharZero k] {R : Table P} (hW : 1 < W) (g : Certified W R)

include g in
theorem recover (h : Good W js) :
    (series hW g).U (letters k js) = R js := by
  funext w
  change extend hW R (letters k js) w = R js w
  rw [extend,out_letters,eval_atoms _ _ _ h]
  split
  · rfl
  rename_i hm
  let m := cutoff I W (index js) w.length
  have d : (m:ℤ)+1 ≤ depth W js := by
    by_contra b
    exact hm fun i hi => le_trans (h.le hi) (show depth W js ≤ (m:ℤ) by omega)
  exact (word_vanish P (tail_mono P d (g.estimate js h)) w le_rfl).symm

include g in
theorem recover_one (h : 1 ≤ Weight.wt W j) :
    (series hW g).U [(deg j,Cut.keyAtom j (1:k))] = R [j] :=
  recover hW g (js:=[j]) (by simpa [Good] using h)

variable (T : Series P W)

omit [CharZero k] in
theorem sampled : Certified W (fun js => T.U (letters k js)) := by
  refine ⟨T.zero,fun js hj => ?_⟩
  have e := T.estimate (bounded k hj)
  rwa [out_letters] at e

theorem sampled_retract (h : Good W js) :
    (series hW (sampled T)).U (letters k js) = T.U (letters k js) :=
  recover hW (sampled T) h

#print axioms recover
#print axioms recover_one
#print axioms sampled
#print axioms sampled_retract
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
