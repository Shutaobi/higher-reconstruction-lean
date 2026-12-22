import HigherReconstruction.HRMarkedCFActualArcCoord31

/-! At each genuine original vertex, keep precisely its incoming
coloured arc subsequence. All other arcs contribute no target action.
This includes any literal codimension-one configuration. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow Grid.CFSource
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {b m : ℕ}
set_option maxHeartbeats 1600000

abbrev CFActualColouredArc31 (b m : ℕ) (I : Type) := Arc b m × Option I

def cfActualArcColourWord31 :
    (l : List (Arc b m)) → (Fin l.length → Option I) → List (CFActualColouredArc31 b m I)
  | [], _ => []
  | a::l, c => (a,c (0 : Fin (l.length+1))) :: cfActualArcColourWord31 l (fun i => c i.succ)

def cfActualArcIncomingColours31 (l : List (CFActualColouredArc31 b m I))
    (v : Vertex b m) : List (Option I) :=
  (l.filter (fun e => e.1.2=v)).map Prod.snd

def cfActualArcOrderedValue31 (P : Palette k I) (x : Inputs (Vertex b m) k I)
    (l : List (CFActualColouredArc31 b m I)) : Exterior k I :=
  Laurent.wedge P
    (fun v => (cfActualArcIncomingColours31 l v).map (fun r => (flag r).hit k))
    (vertices b m) x

theorem cfActualArcOrderedValue_nil31 (P : Palette k I) (x : Inputs (Vertex b m) k I) :
    cfActualArcOrderedValue31 P x [] = ((vertices b m).map x).prod := rfl

theorem cfActualArcOrderedValue_cons31 (P : Palette k I) (x : Inputs (Vertex b m) k I)
    (a : CFActualColouredArc31 b m I) (l : List (CFActualColouredArc31 b m I)) :
    cfActualArcOrderedValue31 P x (a::l) =
      cfActualArcOrderedValue31 P (cfActualArcCoord31 P a.1 a.2 x) l := by
  unfold cfActualArcOrderedValue31 Laurent.wedge
  apply congrArg List.prod
  apply List.map_congr_left
  intro v _
  by_cases h : a.1.2=v <;> simp [h,cfActualArcIncomingColours31,cfActualArcCoord31,Laurent.incoming]

#print axioms cfActualArcOrderedValue_nil31
#print axioms cfActualArcOrderedValue_cons31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
