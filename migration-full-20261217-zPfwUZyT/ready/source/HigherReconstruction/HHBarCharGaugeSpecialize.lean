import HigherReconstruction.HHBarCharGaugeTaylor
import HigherReconstruction.HHBarCharPolynomial
/-! Specialize a finite gauge on the diagonal unit.  The same gauge
is used for every degree and every Hochschild cocycle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Gauge
variable {D : RawDG k g} {x y : L k A} {s : ℤ}
set_option maxHeartbeats 800000

open Ordered (insert exacts insert_add insert_zero)
variable {F H : Op k A} {P Q : Module.End k (Co k A)}

open Valid
namespace Transfers
variable {W : Prism.Odd D} (h : Valid D W.x H) (E : StrictUnit D)
    (r : Transfers D W.x H p P)


def read (D : RawDG k g) (p : ℤ) : D.bar.cycles p →ₗ[k] L k A where
  toFun z := symbol z 1
  map_add' z y := map_add corestrict (z.val 1) (y.val 1)
  map_smul' c z := map_smul corestrict c (z.val 1)

include h r

theorem specialize {m N : ℕ} (hm : m/2 ≤ N) (hex : D.bar.Expires m W.cycle)
    (z : D.bar.cycles p) (t : k) :
    ∃ u : D.bar.cycles p, D.bar.cls p u = D.bar.expAt m W.cycle (D.bar.cls p z) t ∧
      symbol u 1 = coeval z (jet E H t N) := by
  choose u hu e using fun n => scaled_power h E r z t n
  refine ⟨∑ n ∈ Finset.range (N+1), u n,?_,?_⟩
  · rw [map_sum,AlgebraBar.expAt]
    simp_rw [hu]
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
    intro n _ hn
    rw [Finset.mem_range] at hn
    rw [hex p (D.bar.cls p z) n (by omega),smul_zero]
  · change read D p _ = _
    rw [map_sum,jet,map_sum]
    exact Finset.sum_congr rfl (fun n _ => e n)

#print axioms specialize
end Transfers
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
