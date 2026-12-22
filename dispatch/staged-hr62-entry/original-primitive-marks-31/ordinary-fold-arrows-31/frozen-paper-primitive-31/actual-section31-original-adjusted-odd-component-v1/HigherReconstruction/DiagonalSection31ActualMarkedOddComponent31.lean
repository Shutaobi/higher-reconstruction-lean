import HigherReconstruction.OddRoofGeneral

/-! Keep the actual odd interval already constructed in the proof of
`marked_general`, without applying its subsequent ordinary descent. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open Gauge
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) (N : Graph.Network P)
variable {f V : Arrays P} {M : ℤ}

theorem actualMarkedGeneralOdd31 (hf : GaugeData P f)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N)
    (h : Intertwines P f (operations P N true) V) (hv : V [] = 0) (fixed : Fixed V) :
    Joined P .odd M (oddPoint P N) (V-(d P).m) := by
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
  exact ⟨a,b,.rel _ _ ⟨a,b,_,_,e⟩⟩

#print axioms actualMarkedGeneralOdd31
end HigherReconstruction.OddRoof.Taylor.Prism
