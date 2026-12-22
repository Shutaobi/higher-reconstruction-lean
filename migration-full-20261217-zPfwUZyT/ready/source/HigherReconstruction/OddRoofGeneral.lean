import HigherReconstruction.OddRoofMarkedGauge
/-! Extension of the marked path to any fixed uncurved target.
The path itself gives the grading and weight bound at the final value. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable {M : ℤ} {j l : Side} {a₀ b₀ : ℕ → Arrays P}
open Gauge
open Finset
variable [CharZero k] {X U : Arrays P}

variable (N : Graph.Network P) {V : Arrays P}

theorem target_grade (h : V - (d P).m ∈ Pos P .odd M 1) :
    ArrayGraded (gr P) 1 V := by
  classical
  have a := tail_grade P h
  have e : ArrayGraded (gr P) 1 (V-(d P).m+(d P).m) := by
    intro w z hz
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with hz|hz
    · exact a w z hz
    · exact (d P).grade w z hz
  rwa [sub_add_cancel] at e

theorem target_fixed (h : V - (d P).m ∈ Pos P .odd M 1) (hv : V [] = 0)
    (fixed : Fixed V)
    (s : (insertionBar (gr P) V).comp (insertionBar (gr P) V) = 0) :
    MC P .fixed M (V-(d P).m) := by
  refine ⟨⟨⟨h.1,mem_fixed.mpr ?_⟩,h.2⟩,?_⟩
  · rw [d,dg₁_m]
    exact (show rel id chargeQ 0 V V from fixed).sub (mu_fixed P)
  · exact (corrected_square (d P) hv (target_grade P h)).mpr s

theorem marked_general (dr : DRComponentInput k I) (hf : GaugeData P f)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N)
    (h : Intertwines P f (operations P N true) V) (hv : V [] = 0) (fixed : Fixed V) :
    Joined P .even M (evenPoint P N) (restrict P V - mu₀ P) := by
  have s₁ := N.grade.square true s
  have s₂ := target_square P hf h s₁
  have m₁ := (odd_MC_iff P N large).mpr s₁
  have a := map_MC P (inclusion_DR P M) m₁
  have pos : operations P N true - (d P).m ∈ Pos P .odd M 1 := by
    rw [d,dg₁_m]
    exact tail_include P m₁.1
  have e := gauge_interval P hf large pos (graph_graded P N true)
    (uncurved_graph P N true) hv h s₁
  obtain ⟨v,hv₀,eq⟩ := reaches_exists P e.alpha
  rw [reaches_unique P eq e.finish] at hv₀
  have m₂ := target_fixed P hv₀ hv fixed s₂
  have b := map_MC P (inclusion_DR P M) m₂
  rw [show operations P N true - (d P).m = oddPoint P N by rw [d,dg₁_m]; rfl] at e
  have j := through_fixed P dr m₁ m₂ ⟨a,b,.rel _ _ ⟨a,b,_,_,e⟩⟩
  rwa [endpoint_restrict,map_sub,d,dg₁_m,determined P (mu_base P)] at j

#print axioms target_grade
#print axioms target_fixed
#print axioms marked_general
end Prism
end Taylor
end HigherReconstruction.OddRoof
