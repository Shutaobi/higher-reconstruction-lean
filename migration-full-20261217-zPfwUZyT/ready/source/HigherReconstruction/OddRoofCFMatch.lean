import HigherReconstruction.OddRoofCFBalance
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

variable {i j t : Key I} {X Y : LP k I} 


omit [Fintype I] [DecidableEq I] in
theorem read_shift (x : La k I) (r a : ℤ) :
    (up k I a * x) (r+a) = x r := by
  induction x using Finsupp.induction_linear with
  | zero => rw [mul_zero]; rfl
  | add x y hx hy =>
    rw [mul_add,Finsupp.add_apply,Finsupp.add_apply,hx,hy]
  | single s y =>
    change (up k I a * mon s y) (r+a) = Finsupp.single s y r
    rw [up,Weight.monomial_prod,one_mul,add_comm a s]
    change Finsupp.single (s+a) y (r+a) = Finsupp.single s y r
    simp [Finsupp.single_apply]

omit [Fintype I] in
theorem read_rebase (x : LP k I) (j : Key I) :
    Weight.entry (rise j (eta j.s)) (rebase k I x) = Weight.entry j x := by
  rw [Weight.entry_apply,Weight.entry_apply,rise,rebase_at,read_shift]

omit [Fintype I] in
theorem read_ordinary (o : Labels I) (k : Type) [Field k] (i t : Key I) :
    Weight.entry (rise t (eta t.s)) (ordinary k o i) = if t=i then 1 else 0 := by
  rw [ordinary_eq,read_rebase,Cut.entry_keyAtom]

theorem actual_bracket (o : Labels I) (k : Type) [Field k] (i j : Key I) :
    bracket o (deg i+1) (ordinary k o i) (ordinary k o j) =
      rebase k I (Weight.br o (deg i) (deg j) (Cut.keyAtom i (1:k)) (Cut.keyAtom j (1:k))) := by
  have h := p29 o (ordinary_colour k o i) (ordinary_colour k o j)
  rw [ordinary_eq,ordinary_eq,bilateral_sum o (Sym.Power.Slice.Bar.Square.atom_grade k i).colour
    (Sym.Power.Slice.Bar.Square.atom_grade k j).colour,map_smul] at h
  have e := congrArg ((χ k (deg i)) • ·) h.symm
  dsimp only at e
  rw [smul_smul,smul_smul,Weight.sign_square,one_smul,one_smul] at e
  rwa [ordinary_eq,ordinary_eq]

theorem raw_pair (o : Labels I) (k : Type) [Field k] (i j : Key I) :
    bilateral o (deg i+1) (deg j+1) (ordinary k o i) (ordinary k o j) =
      -rebase k I (pair o k i j) := by
  rw [p29 o (ordinary_colour k o i) (ordinary_colour k o j),actual_bracket]
  change _ = -rebase k I (χ k (deg i-1) • Weight.br o (deg i) (deg j)
    (Cut.keyAtom i (1:k)) (Cut.keyAtom j (1:k)))
  have h : χ k (deg i) = -χ k (deg i-1) := by
    rw [← Weight.sign_step,sub_add_cancel]
  rw [map_smul,h,Weight.negPoly]

/-- CF p.29 bilateral collision read back at the polynomial-key coefficient.
The fixed-order read undoes the Euler transport by read_ordinary. -/
def B (o : Labels I) (k : Type) [Field k] (i j t : Key I) : k :=
  Weight.entry (rise t (eta t.s)) (bilateral o (deg i+1) (deg j+1)
    (ordinary k o i) (ordinary k o j))

theorem match_entry (o : Labels I) (k : Type) [Field k] (i j t : Key I) :
    B o k i j t = -Weight.entry t (pair o k i j) := by
  rw [B,raw_pair,map_neg,read_rebase]


#print axioms read_shift
#print axioms read_rebase
#print axioms read_ordinary
#print axioms actual_bracket
#print axioms raw_pair
#print axioms match_entry
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
