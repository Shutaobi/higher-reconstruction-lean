import HigherReconstruction.DiagonalSection31CFActualFixedGridBlocks31
import HigherReconstruction.OddRoofProbeLocal

/-! Genuine linearity of the same extension and its source bracket
block in a single positive-source slot. Read off the varying position
in the frozen ordered partition, without identifying the two blocks. -/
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

open Function
open Probe (Linear typed here away all_part)
variable [CharZero k] {R : Table P} (hW : 1 < W)
variable {n : ℕ} {i : Fin n} {s : Finset (Fin n)}

omit [CharZero k] in
theorem fixedExtendSlot31 (u v : Word k I) (p : ℤ) :
    Linear (fun a => extend hW R (u++(p,a)::v)) := by
  exact ⟨{ toFun a := extend hW R (u++(p,a)::v)
           map_add' := extend_add hW R u v p
           map_smul' := extend_scale hW R u v p },fun _ => rfl⟩

theorem fixedExtendOneBlockSlot31 (x : Fin n → LP k I) (p : Fin n → ℤ) (hi : i ∈ s) :
    Linear (fun a => extend hW R (part (typed p (update x i a)) s)) := by
  obtain ⟨l,r,e⟩ := here x p hi
  simp only [e]
  exact fixedExtendSlot31 (R:=R) hW l r _

theorem fixedExtendAllSlot31 (x : Fin n → LP k I) (p : Fin n → ℤ) (i : Fin n) :
    Linear (fun a => extend hW R (List.ofFn (typed p (update x i a)))) := by
  simpa only [all_part] using fixedExtendOneBlockSlot31 (R:=R) hW x p (mem_univ i)

theorem fixedIncomingBinarySlot31 (o : Weight.Labels I) (u v t : Word k I) (r : ℤ) :
    Linear (fun a => fixedIncoming31 hW R o (u++(r,a)::v) t) := by
  match u,v with
  | [],[b] =>
    exact (fixedExtendSlot31 (R:=R) hW [] t (r+b.1)).pre
      (Weight.χ k (r-1) • (Weight.br o r b.1).flip b.2)
  | [b],[] =>
    exact (fixedExtendSlot31 (R:=R) hW [] t (b.1+r)).pre
      (Weight.χ k (shift b) • Weight.br o b.1 r b.2)
  | [],[] | [],_::_::_ | [_],_::_ | [_,_],_ | _::_::_::_,_ => exact Probe.zero (P:=P)

theorem fixedIncomingTrailerSlot31 (o : Weight.Labels I) (u v t : Word k I) (r : ℤ) :
    Linear (fun a => fixedIncoming31 hW R o t (u++(r,a)::v)) := by
  match t with
  | [b,c] => exact fixedExtendSlot31 (R:=R) hW (combine o b c::u) v r
  | [] | [_] | _::_::_::_ => exact Probe.zero (P:=P)

theorem fixedIncomingSlot31 (o : Weight.Labels I) (x : Fin n → LP k I) (p : Fin n → ℤ)
    (i : Fin n) (s : Finset (Fin n)) :
    Linear (fun a => fixedIncoming31 hW R o (part (typed p (update x i a)) s)
      (part (typed p (update x i a)) sᶜ)) := by
  by_cases e : i ∈ s
  · obtain ⟨l,r,hl⟩ := here x p e
    simp only [hl,away x p (show i ∉ sᶜ from notMem_compl.mpr e)]
    exact fixedIncomingBinarySlot31 (R:=R) hW o l r _ _
  obtain ⟨l,r,hl⟩ := here x p (mem_compl.mpr e)
  simp only [hl,away x p e]
  exact fixedIncomingTrailerSlot31 (R:=R) hW o l r _ _

#print axioms fixedExtendSlot31
#print axioms fixedExtendOneBlockSlot31
#print axioms fixedExtendAllSlot31
#print axioms fixedIncomingBinarySlot31
#print axioms fixedIncomingTrailerSlot31
#print axioms fixedIncomingSlot31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
