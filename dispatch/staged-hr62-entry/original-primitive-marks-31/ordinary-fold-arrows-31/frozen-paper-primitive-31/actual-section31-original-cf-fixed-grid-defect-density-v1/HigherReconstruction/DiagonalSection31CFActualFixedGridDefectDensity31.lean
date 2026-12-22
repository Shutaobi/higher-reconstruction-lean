import HigherReconstruction.DiagonalSection31CFActualFixedGridDefectLinear31
import HigherReconstruction.OddRoofProbeDensity
import HigherReconstruction.DiagonalNormalTupleDetect

/-! Coefficientwise adic density in the genuine fixed odd tail, for the
same defect (not equality obtained by projection to even cohomology).
The original tuple-density proof is already side-parametric. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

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
variable {P : Palette k I} {W : ℕ}
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical

open Probe (typed output scaled letter_pos)
variable [CharZero k] {R : Table P} (hW : 1 < W) (o : Weight.Labels I)

theorem fixedDefectScaledAtoms31
    (a : ∀ {n : ℕ} (j : Fin n → Key I), (∀ i, 1 ≤ Weight.wt W (j i)) →
      fixedRaw31 hW R o (fun i => atom k (j i)) = 0)
    {n : ℕ} (p : Fin n → ℤ) (j : Fin n → Key I) (c : Fin n → k)
    (hp : ∀ i, Weight.deg (j i).s (j i).r = p i) (hj : ∀ i, 1 ≤ Weight.wt W (j i)) :
    fixedDefect31 hW R o p (fun i => Cut.keyAtom (j i) (c i)) = 0 := by
  let x : Fin n → LP k I := fun i => Cut.keyAtom (j i) (1:k)
  have hx : fixedDefect31 hW R o p x = 0 := by
    have h : typed p x = fun i => atom k (j i) := by
      funext i
      simp only [typed,Grid.atom,Grid.deg,hp,x]
    rw [fixedDefect31,h]
    exact a j hj
  have h : (fun i => Cut.keyAtom (j i) (c i)) = fun i => c i • x i :=
    funext fun i => Grid.key_scale (j i) (c i)
  rw [h]
  exact scaled (fun y i => fixedDefectLinear31 (R:=R) hW o y p i) x hx c

theorem fixedDefectDensity31 (g : FixedGuard31 W R 0 0)
    (a : ∀ {n : ℕ} (j : Fin n → Key I), (∀ i, 1 ≤ Weight.wt W (j i)) →
      fixedRaw31 hW R o (fun i => atom k (j i)) = 0)
    {n : ℕ} (p : Fin n → ℤ) (x : Fin n → LP k I)
    (hx : ∀ i, x i ∈ Weight.Pos k I W (p i)) : fixedDefect31 hW R o p x = 0 :=
  Cut.vanishes_on_tuples P W .fixed n p (output p univ+1) (fixedDefect31 hW R o p) hW
    (fun y _ i c e _ _ => (fixedDefectLinear31 (R:=R) hW o y p i).add c e)
    (fixedDefectFiltered31 hW g o p) (fixedDefectScaledAtoms31 (R:=R) hW o a p) x hx

theorem fixedRawDensity31 (g : FixedGuard31 W R 0 0)
    (a : ∀ {n : ℕ} (j : Fin n → Key I), (∀ i, 1 ≤ Weight.wt W (j i)) →
      fixedRaw31 hW R o (fun i => atom k (j i)) = 0)
    {n : ℕ} (x : Fin n → Letter k I) {r : ℤ} (hb : Bound W r (List.ofFn x)) :
    fixedRaw31 hW R o x = 0 := by
  have h := fixedDefectDensity31 hW o g a (fun i => (x i).1) (fun i => (x i).2)
    (fun i => letter_pos hb (x i) (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have e : typed (fun i => (x i).1) (fun i => (x i).2) = x := rfl
  rw [fixedDefect31,e] at h
  exact h

#print axioms fixedDefectScaledAtoms31
#print axioms fixedDefectDensity31
#print axioms fixedRawDensity31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
