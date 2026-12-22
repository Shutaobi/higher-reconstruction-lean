import HigherReconstruction.HRMarkedCFOriginalAffineOrbitHomeomorphism31
import Mathlib.Topology.Order.OrderClosed

/-! The same original normalized CF domain is open in the genuine
finite affine coordinates. Consequently each actual displayed
direction through an actual point stays within that very chart
for t near zero, as needed when reading smooth local derivatives. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Filter Set
open scoped Topology Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [TopologicalSpace K] [OrderClosedTopology K]
variable {b m : ℕ}
set_option maxHeartbeats 1400000

def cfOriginalOpenChartDomain31 (K : Type z) [Field K] [LinearOrder K] (b m : ℕ) :
    Set (Chart K b m) :=
  {x | (∀ i, 0 < (aerial x i).2) ∧ Function.Injective (aerial x) ∧ StrictMono (fun j => x (.inr j))}

omit [LinearOrder K] [OrderClosedTopology K] in
theorem cfOriginalChartAerial_continuous31 (i : Fin (b+1)) :
    Continuous (fun x : Chart K b m => aerial x i) := by
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i =>
    exact (continuous_apply (.inl (i,false) : Slot b m)).prodMk
      (continuous_apply (.inl (i,true) : Slot b m))

theorem cfOriginalOpenChartDomain_open31 : IsOpen (cfOriginalOpenChartDomain31 K b m) := by
  have hpos : IsOpen { x : Chart K b m | ∀ i, 0 < (aerial x i).2 } := by
    rw [show { x : Chart K b m | ∀ i, 0 < (aerial x i).2 } =
      ⋂ i : Fin (b+1), { x : Chart K b m | 0 < (aerial x i).2 } from by ext x; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (cfOriginalChartAerial_continuous31 (K:=K) (b:=b) (m:=m) i).snd
  have hdist : IsOpen { x : Chart K b m | Function.Injective (aerial x) } := by
    rw [show { x : Chart K b m | Function.Injective (aerial x) } =
      ⋂ i : Fin (b+1), ⋂ j : Fin (b+1), { x : Chart K b m | i ≠ j → aerial x i ≠ aerial x j } from by
        ext x
        simp only [Set.mem_setOf_eq,Set.mem_iInter]
        constructor
        · intro h i j hij; exact fun e => hij (h e)
        · intro h i j e; by_contra hij; exact h i j hij e]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases h : i=j
    · have hh : { x : Chart K b m | i ≠ j → aerial x i ≠ aerial x j } = Set.univ := by
        ext x
        simp [h]
      rw [hh]
      exact isOpen_univ
    · have hh : { x : Chart K b m | i ≠ j → aerial x i ≠ aerial x j } =
          { x : Chart K b m | aerial x i = aerial x j }ᶜ := by
        ext x
        simp [h]
      rw [hh]
      exact (isClosed_eq (cfOriginalChartAerial_continuous31 (K:=K) (b:=b) (m:=m) i)
        (cfOriginalChartAerial_continuous31 (K:=K) (b:=b) (m:=m) j)).isOpen_compl
  have hreal : IsOpen { x : Chart K b m | StrictMono (fun j : Fin m => x (.inr j)) } := by
    rw [show { x : Chart K b m | StrictMono (fun j : Fin m => x (.inr j)) } =
      ⋂ i : Fin m, ⋂ j : Fin m, { x : Chart K b m | i<j → x (.inr i) < x (.inr j) } from by
        ext x
        simp only [Set.mem_setOf_eq,Set.mem_iInter,StrictMono]]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases h : i < j
    · simpa only [h,true_implies] using
        (isOpen_lt (continuous_apply (.inr i : Slot b m)) (continuous_apply (.inr j : Slot b m)))
    · have hh : { x : Chart K b m | i<j → x (.inr i) < x (.inr j) } = Set.univ := by
        ext x
        simp [h]
      rw [hh]
      exact isOpen_univ
  exact hpos.inter (hdist.inter hreal)

variable [IsTopologicalRing K]

theorem cfOriginalOpenChartLine_eventually31 (x : OpenChart K b m) (v : Chart K b m) :
    ∀ᶠ t in 𝓝 (0:K), x.val+t • v ∈ cfOriginalOpenChartDomain31 K b m := by
  have h : Continuous (fun t : K => x.val+t • v) := by
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hopen := cfOriginalOpenChartDomain_open31 (K:=K) (b:=b) (m:=m)
  have h0 : (0:K) ∈ (fun t : K => x.val+t • v) ⁻¹' cfOriginalOpenChartDomain31 K b m := by
    change x.val+(0:K) • v ∈ cfOriginalOpenChartDomain31 K b m
    rw [zero_smul,add_zero]
    exact x.property
  exact (hopen.preimage h).mem_nhds h0

theorem cfOriginalOpenChartLine_punctured31 (x : OpenChart K b m) (v : Chart K b m) :
    ∀ᶠ t in 𝓝[{t : K | t ≠ 0}] (0:K), x.val+t • v ∈ cfOriginalOpenChartDomain31 K b m :=
  (cfOriginalOpenChartLine_eventually31 x v).filter_mono nhdsWithin_le_nhds

#print axioms cfOriginalChartAerial_continuous31
#print axioms cfOriginalOpenChartDomain_open31
#print axioms cfOriginalOpenChartLine_eventually31
#print axioms cfOriginalOpenChartLine_punctured31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
