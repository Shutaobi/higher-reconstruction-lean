import HigherReconstruction.OddRoofGridExtend
import HigherReconstruction.HHAngularGraphPureTail

/-! Exact monomial carrier of one unsummed source bidegree. Its
inhabited keys have the original arity/internal/exterior indices,
not an arbitrary set of weight-equivalent keys. The one original
finite Grid extension keeps these same three supports. -/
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

open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge (Geometry)
open scoped BigOperators

def FirstKeySlice31 (n a e : ℤ) (x : LP k I) : Prop :=
  ∀ j : Key I, Weight.entry j x ≠ 0 →
    Geometry.order j = n ∧ Geometry.intChange j = a ∧ Geometry.extChange j = e

theorem oneLetterEval31 (hW : 1 < W) (m : ℕ) (R : Table P) (p : ℤ) (x : LP k I) :
    eval hW m R [(p,x)] = ∑ j ∈ keys I hW p m, Weight.entry j x • R [j] := rfl

theorem fixedFirstGridSlice31 (hW : 1 < W) (R : Table P) (p n a e : ℤ) (x : LP k I)
    (hx : FirstKeySlice31 n a e x)
    (hR : ∀ j : Key I, Slice P true (Geometry.order j) (Geometry.intChange j)
      (Geometry.extChange j) (R [j])) :
    Slice P true n a e (extend hW R [(p,x)]) := by
  intro w z hz
  let m := cutoff I W p w.length
  have hh : extend hW R [(p,x)] w z =
      ∑ j ∈ keys I hW p m, Weight.entry j x * R [j] w z := by
    change eval hW (cutoff I W (out ([(p,x)] : Word k I)) w.length) R [(p,x)] w z = _
    rw [out_one,oneLetterEval31]
    simp only [sum_apply,Pi.smul_apply,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,m]
  have hnz : (∑ j ∈ keys I hW p m, Weight.entry j x * R [j] w z) ≠ 0 :=
    hh ▸ Finsupp.mem_support_iff.mp hz
  have hJ : ∃ j ∈ keys I hW p m, Weight.entry j x * R [j] w z ≠ 0 := by
    by_contra! H
    exact hnz (Finset.sum_eq_zero H)
  obtain ⟨j,_,hj⟩ := hJ
  have hentry : Weight.entry j x ≠ 0 := by
    intro he
    exact hj (by rw [he,zero_mul])
  have hr : R [j] w z ≠ 0 := by
    intro he
    exact hj (by rw [he,mul_zero])
  obtain ⟨hN,hA,hE⟩ := hx j hentry
  have hl := hR j w z (Finsupp.mem_support_iff.mpr hr)
  rwa [hN,hA,hE] at hl

#print axioms oneLetterEval31
#print axioms fixedFirstGridSlice31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
