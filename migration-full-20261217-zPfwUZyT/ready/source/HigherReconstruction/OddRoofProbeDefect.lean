import HigherReconstruction.OddRoofProbeWeight
/-! The actual off-shell Taylor defect, not a coefficient counter.
Its restriction to each slot is filtration-preserving at every tail
while all the remaining slots are positive. -/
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
variable [CharZero k] (T : Series P W) (o : Weight.Labels I)

def raw (a : Fin n → Letter k I) :=
  (dAt P .even (out (List.ofFn a)) (T.U (List.ofFn a)) +
    (2:k)⁻¹ • (∑ s : Finset (Fin n), koszul a s • T.outgoing (part a s) (part a sᶜ))) -
      ∑ s : Finset (Fin n), koszul a s • T.incoming o (part a s) (part a sᶜ)

def defect (p : Fin n → ℤ) (x : Fin n → LP k I) := raw T o (typed p x)

theorem Fits.estimate (h : Fits W p d x) :
    defect T o p x ∈ tail P .even W (∑ i, d i) (output p univ + 1) := by
  have e := tail_d P (T.estimate h.full)
  rw [total_grade] at e
  rw [defect,raw,total_grade]
  refine Submodule.sub_mem _ (Submodule.add_mem _ e (Submodule.smul_mem _ _ ?_)) ?_
  · exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (h.out_block T s)
  · exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (h.in_block T o s)

theorem filtered (p : Fin n → ℤ) (x : Fin n → LP k I)
    (hx : ∀ j, x j ∈ Weight.Pos k I W (p j)) (i : Fin n) {r : ℤ} {a : LP k I}
    (hr : 1 ≤ r) (ha : a ∈ Weight.space k I W (p i) r) :
    defect T o p (update x i a) ∈ tail P .even W r (output p univ + 1) := by
  let d : Fin n → ℤ := fun j => if j=i then r else 1
  have h : Fits W p d (update x i a) := by
    intro j
    by_cases e : j=i
    · subst j
      rw [update_self]
      simpa only [d,if_true] using And.intro hr ha
    rw [update_of_ne e]
    simp only [d,if_neg e]
    exact ⟨le_rfl,hx j⟩
  apply tail_mono P _ (h.estimate T o)
  have hle := single_le_sum (f:=d) (fun j _ => le_trans zero_le_one (h j).1) (mem_univ i)
  simpa only [d,if_true] using hle

#print axioms raw
#print axioms Fits.estimate
#print axioms filtered
end Probe
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
