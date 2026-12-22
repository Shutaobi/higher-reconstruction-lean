import HigherReconstruction.DiagonalAngularFaceCFSource
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace StarCluster
variable {m b s l : ℕ}

/-- Input ordering is specified by actual labelled ground indices and
the ordered quotient. A cluster member maps to mark; external members
retain their independently supplied quotient slots. -/
structure Index (m s l : ℕ) where
  split : Fin m ≃ Fin s ⊕ Fin l
  quotient : Fin 1 ⊕ Fin l ≃ Fin (l+1)

namespace Index
variable (C : Index m s l)

def mark := C.quotient (.inl 0)
def collapse (j : Fin m) := Sum.elim (fun _ => C.mark) (fun k => C.quotient (.inr k)) (C.split j)

def embed (i : Fin (b+1)) : Fin (b+2) :=
  Fin.cases 0 (fun i => i.succ.succ) i

def moving : Fin (b+2) := 1

def chart (e : K) (y : Fin s → K) (x : Chart K b (l+1)) : Chart K (b+1) m
  | .inl (i,f) => Fin.cases (if f then e else x (.inr C.mark))
      (fun q => x (.inl (q,f))) i
  | .inr j => Sum.elim (fun i => x (.inr C.mark)+e*y i)
      (fun i => x (.inr (C.quotient (.inr i)))) (C.split j)

def tangentChart (e : K) (dy : Fin s → K) (u : Chart K b (l+1)) : Chart K (b+1) m
  | .inl (i,f) => Fin.cases (if f then 0 else u (.inr C.mark))
      (fun q => u (.inl (q,f))) i
  | .inr j => Sum.elim (fun i => u (.inr C.mark)+e*dy i)
      (fun i => u (.inr (C.quotient (.inr i)))) (C.split j)

theorem aerial_embed (e : K) (y : Fin s → K) (x : Chart K b (l+1)) (i : Fin (b+1)) :
    aerial (C.chart e y x) (embed i) = aerial x i := by
  cases i using Fin.cases <;> rfl

theorem speed_embed (e : K) (dy : Fin s → K) (u : Chart K b (l+1)) (i : Fin (b+1)) :
    speed (C.tangentChart e dy u) (embed i) = speed u i := by
  cases i using Fin.cases <;> rfl

theorem inner_ground (i : Fin s) {e : K} (he : e ≠ 0) (y dy : Fin s → K)
    (x u : Chart K b (l+1)) :
    form (C.chart e y x) (C.tangentChart e dy u) moving (.inr (C.split.symm (.inl i))) =
      RealCluster.ground (y i) (dy i) := by
  have q := RealCluster.inner he (x (.inr C.mark)) (y i) (u (.inr C.mark)) (dy i)
  change dArg (C.chart e y x (.inr (C.split.symm (.inl i)))-x (.inr C.mark),0-e)
      (C.tangentChart e dy u (.inr (C.split.symm (.inl i)))-u (.inr C.mark),0-0) -
    dArg (C.chart e y x (.inr (C.split.symm (.inl i)))-x (.inr C.mark),0-(-e))
      (C.tangentChart e dy u (.inr (C.split.symm (.inl i)))-u (.inr C.mark),0-(-0)) = _
  simpa only [chart,tangentChart,Equiv.apply_symm_apply] using q

theorem point_face (j : Fin m) (y : Fin s → K) (x : Chart K b (l+1)) :
    point (C.chart 0 y x) (.inr j) = point x (.inr (C.collapse j)) := by
  change (C.chart 0 y x (.inr j),0) = (x (.inr (C.collapse j)),0)
  cases h : C.split j <;> simp [chart,collapse,h]

theorem tangent_face (j : Fin m) (dy : Fin s → K) (u : Chart K b (l+1)) :
    tangent (C.tangentChart 0 dy u) (.inr j) = tangent u (.inr (C.collapse j)) := by
  change (C.tangentChart 0 dy u (.inr j),0) = (u (.inr (C.collapse j)),0)
  cases h : C.split j <;> simp [tangentChart,collapse,h]

theorem outer_ground_face (i : Fin (b+1)) (j : Fin m) (y dy : Fin s → K)
    (x u : Chart K b (l+1)) :
    form (C.chart 0 y x) (C.tangentChart 0 dy u) (embed i) (.inr j) =
      form x u i (.inr (C.collapse j)) := by
  rw [form,C.aerial_embed,C.speed_embed,C.point_face,C.tangent_face,← form]

theorem outer_aerial (i j : Fin (b+1)) (e : K) (y dy : Fin s → K) (x u : Chart K b (l+1)) :
    form (C.chart e y x) (C.tangentChart e dy u) (embed i) (.inl (embed j)) =
      form x u i (.inl j) := by
  simp only [form,point,tangent,Sum.elim_inl,C.aerial_embed,C.speed_embed]

theorem moving_outside_ground (j : Fin l) (e : K) (y dy : Fin s → K) (x u : Chart K b (l+1)) :
    form (C.chart e y x) (C.tangentChart e dy u) moving (.inr (C.split.symm (.inr j))) =
      ManyGrounds.movingOther e (x (.inr (C.quotient (.inr j))) - x (.inr C.mark))
        (u (.inr (C.quotient (.inr j))) - u (.inr C.mark)) := by
  change dArg (C.chart e y x (.inr (C.split.symm (.inr j)))-x (.inr C.mark),0-e)
      (C.tangentChart e dy u (.inr (C.split.symm (.inr j)))-u (.inr C.mark),0-0) -
    dArg (C.chart e y x (.inr (C.split.symm (.inr j)))-x (.inr C.mark),0-(-e))
      (C.tangentChart e dy u (.inr (C.split.symm (.inr j)))-u (.inr C.mark),0-(-0)) = _
  simp [chart,tangentChart,ManyGrounds.movingOther]

#print axioms inner_ground
#print axioms outer_ground_face
#print axioms outer_aerial
#print axioms moving_outside_ground
end Index
end StarCluster

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

