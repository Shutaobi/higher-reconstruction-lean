import HigherReconstruction.DiagonalSection31CFActualFixedGridExtend31
import HigherReconstruction.OddRoofGridBand

/-! At a held ground word the actual fixed Taylor repeat evaluates
in any finite band containing its native cutoff. In particular a
fixed band can serve an entire integer grid of the same exterior
length; no convergence or completed tensor interchange is assumed. -/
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

variable [CharZero k] (hW : 1 < W) {R : Table P} (g : FixedGuard31 W R 0 0)

include g in
theorem fixedRepeatQuad31 (x : LP k I) (n : ℕ) (w : List (E P)) {m : ℕ}
    (hm : cutoff I W 1 w.length ≤ m) :
    extend hW R (List.replicate n (1,x)) w =
      quad (keys I hW 1 m) x n (fun ks => R ks w) := by
  let r := cutoff I W 1 w.length
  have e : out (List.replicate n (1,x)) = 1 := out_repeat x n []
  rw [extend,e,eval,run_quad]
  simp only [List.nil_append]
  apply quad_subset
  · intro j hj
    obtain ⟨hd,hj',hb⟩ := mem_keys.mp hj
    exact mem_keys.mpr ⟨hd,hj',by omega⟩
  intro js _ hj bad
  obtain ⟨j,hj',ht⟩ := bad
  obtain ⟨d,t,_⟩ := mem_keys.mp (hj j hj')
  have hu : (r:ℤ) < Weight.wt W j :=
    lt_of_not_ge (fun e' => ht (mem_keys.mpr ⟨d,t,e'⟩))
  have hg : Good W js := fun i hi => (mem_keys.mp (hj i hi)).2.1
  have hle : (r:ℤ)+1 ≤ depth W js := by
    have := hg.le hj'
    omega
  have ht : R js ∈ tail P .fixed (W:ℤ) (depth W js) (index js) := by
    simpa only [add_zero] using g js hg
  rw [index_one (fun i hi => (mem_keys.mp (hj i hi)).1)] at ht
  exact word_vanish P (tail_mono P hle ht) w le_rfl

#print axioms fixedRepeatQuad31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
