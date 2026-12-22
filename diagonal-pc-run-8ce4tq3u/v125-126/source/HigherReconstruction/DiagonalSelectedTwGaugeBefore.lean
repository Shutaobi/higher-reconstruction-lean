import HigherReconstruction.HHAngularRoofMiddle
/-!
# The actual odd interval *before* Dolgushev–Rogers
The endpoints are the original odd graph and the graph transferred by
the very same unary map. Both are checked in the fixed complex. The
interval is taken in the odd complex only; it need not be fixed.
-/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
universe u v z z'
variable {k : Type u} {I J : Type v} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]
set_option maxHeartbeats 1250000
namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
set_option maxRecDepth 5700
set_option synthInstance.maxHeartbeats 190000

namespace Before
open Gauge
variable (P : Palette k I) (N : Graph.Network P)
    {M : ℤ} {f V : Arrays P}

theorem interval (hf : GaugeData P f)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N)
    (h : Intertwines P f (operations P N true) V) (hv : V [] = 0) (fixed : Fixed V) :
    MC P .fixed M (oddPoint P N) ∧ MC P .fixed M (V - mu₁ P) ∧
      Joined P .odd M (oddPoint P N) (V - mu₁ P) := by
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
  have j : Joined P .odd M (oddPoint P N) (V - (d P).m) :=
    ⟨a,b,.rel _ _ ⟨a,b,_,_,e⟩⟩
  rw [d,dg₁_m] at m₂ j
  exact ⟨m₁,m₂,j⟩

end Before

namespace LinearRoof
variable (P : Palette k I) (R : Palette k J)
    (N : Graph.Network P) (Y : Graph.Network R)
    {F : List (E P) → Letters k (E R)} {M : ℤ}

def BeforeOdd (M : ℤ) (L : Unary.Strict (oddWeights k I) (oddWeights k J)) : Prop :=
  let t := Unary.Taylor.transfer (up L P R) (oddPoint R Y)
  MC P .fixed M (oddPoint P N) ∧ MC P .fixed M t ∧ Joined P .odd M (oddPoint P N) t

theorem before_odd
    (a : Unary.Taylor.Input P.oddFrame R.oddFrame F (operations P N true) (operations R Y true))
    (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)
    (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N) :
    BeforeOdd P R N Y M a.odd.toStrict := by
  obtain ⟨hg,he⟩ := adjustment P R N Y a strict
  unfold BeforeOdd
  rw [transfer_odd_point]
  exact Before.interval P N hg large s he (transfer_uncurved a.odd.toStrict P R Y)
    (transfer_fixed a.odd.toStrict P R Y)

#print axioms Before.interval
#print axioms before_odd
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
