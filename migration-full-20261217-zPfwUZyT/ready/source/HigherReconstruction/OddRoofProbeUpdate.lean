import HigherReconstruction.OddRoofProbeBlocks
/-! For each unshuffle exactly one block has the chosen input, in a
well-defined position. The other block, and the sign, are unchanged. -/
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
namespace Probe
open scoped Classical
variable {n : ℕ} {p d : Fin n → ℤ} {s : Finset (Fin n)}
    {x : Fin n → LP k I} {i : Fin n} {r b : ℤ} {u v : Word k I}
open Function
variable (x : Fin n → LP k I) (p : Fin n → ℤ)

omit [Fintype I] [DecidableEq I] in
theorem remote {l : List (Fin n)} (h : i ∉ l) (a : LP k I) :
    l.map (typed p (update x i a)) = l.map (typed p x) := by
  apply List.map_congr_left
  intro j hj
  have e : j ≠ i := fun e => h (e ▸ hj)
  simp only [typed,update_of_ne e]

omit [Fintype I] [DecidableEq I] in
theorem away (hi : i ∉ s) (a : LP k I) :
    part (typed p (update x i a)) s = part (typed p x) s :=
  remote x p (l:=order s) (mt order_mem.mp hi) a

omit [Fintype I] [DecidableEq I] in
theorem here (hi : i ∈ s) :
    ∃ u v : Word k I, ∀ a, part (typed p (update x i a)) s = u++(p i,a)::v := by
  obtain ⟨l,r,e⟩ := List.append_of_mem (order_mem.mpr hi)
  have h := order_unique s
  rw [e,List.nodup_append,List.nodup_cons] at h
  have hl : i ∉ l := fun g => h.2.2 i g i List.mem_cons_self rfl
  refine ⟨l.map (typed p x),r.map (typed p x),?_⟩
  intro a
  change (order s).map _ = _
  rw [e,List.map_append,List.map_cons,remote x p hl,remote x p h.2.1.1]
  simp only [typed,update_self]

omit [Fintype I] [DecidableEq I] in
theorem fixed_sign (i : Fin n) (a : LP k I) (s : Finset (Fin n)) :
    koszul (typed p (update x i a)) s = koszul (typed p x) s := rfl

#print axioms remote
#print axioms away
#print axioms here
#print axioms fixed_sign
end Probe
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
