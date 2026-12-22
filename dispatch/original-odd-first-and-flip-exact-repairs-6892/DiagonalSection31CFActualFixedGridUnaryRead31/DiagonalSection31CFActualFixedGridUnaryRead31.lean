import HigherReconstruction.DiagonalSection31CFActualFixedGridBlocks31
import HigherReconstruction.OddRoofProbeBlocks

/-! On the actual one-slot tensor, every binary input block is empty
and every binary output term has a zero zeroth row on one side.
The signed quadrature's true defect is exactly the native differential
of its genuine first Taylor. -/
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

open Probe (all_part)
variable [CharZero k] {R : Table P} (hW : 1 < W)

omit [CharZero k] in
theorem fixedGridExtendNilRead31 (hR : R [] = 0) :
    extend hW R [] = 0 := by
  funext w
  change R [] w = 0
  rw [hR]
  rfl

theorem fixedRawUnaryRead31 (hR : R [] = 0) (o : Weight.Labels I) (p : ℤ) (x : LP k I) :
    fixedRaw31 hW R o (fun _ : Fin 1 => (p,x)) =
      dAt P .fixed p (extend hW R [(p,x)]) := by
  let a : Fin 1 → Letter k I := fun _ => (p,x)
  change fixedRaw31 hW R o a = _
  have hlist : List.ofFn a = [(p,x)] := by simp [a,List.ofFn_succ]
  have he : part a ∅ = [] := by simp [part]
  have hu : part a univ = [(p,x)] := (all_part a).trans hlist
  have hs (s : Finset (Fin 1)) : s = ∅ ∨ s = univ := by
    by_cases e : (0:Fin 1) ∈ s
    · right
      ext i
      have h : i = 0 := Subsingleton.elim _ _
      subst i
      simp [e]
    · left
      ext i
      have h : i = 0 := Subsingleton.elim _ _
      subst i
      simp [e]
  have hce : (∅ : Finset (Fin 1))ᶜ = univ := by simp
  have hcu : (univ : Finset (Fin 1))ᶜ = ∅ := by simp
  have hz := fixedGridExtendNilRead31 hW hR
  have hzL : fixedOutgoing31 hW R [] [(p,x)] = 0 := by
    change Weight.χ k (out ([] : Word k I)-1) •
      bracket (wt true P.g) (out ([] : Word k I)) (out ([(p,x)] : Word k I))
        (extend hW R []) (extend hW R [(p,x)]) = 0
    rw [hz,← bracketL_eval,map_zero,LinearMap.zero_apply,smul_zero]
  have hzR : fixedOutgoing31 hW R [(p,x)] [] = 0 := by
    change Weight.χ k (out ([(p,x)] : Word k I)-1) •
      bracket (wt true P.g) (out ([(p,x)] : Word k I)) (out ([] : Word k I))
        (extend hW R [(p,x)]) (extend hW R []) = 0
    rw [hz,← bracketL_eval,map_zero,smul_zero]
  have hout : (∑ s : Finset (Fin 1), koszul a s •
      fixedOutgoing31 hW R (part a s) (part a sᶜ)) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    rcases hs s with h|h
    · rw [h,hce,he,hu,hzL,smul_zero]
    · rw [h,hcu,he,hu,hzR,smul_zero]
  have hin : (∑ s : Finset (Fin 1), koszul a s •
      fixedIncoming31 hW R o (part a s) (part a sᶜ)) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    rcases hs s with h|h
    · rw [h,hce,he,hu]
      exact smul_zero _
    · rw [h,hcu,he,hu]
      exact smul_zero _
  rw [fixedRaw31,hout,hin,hlist,out_one,smul_zero,add_zero,sub_zero]

#print axioms fixedGridExtendNilRead31
#print axioms fixedRawUnaryRead31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
