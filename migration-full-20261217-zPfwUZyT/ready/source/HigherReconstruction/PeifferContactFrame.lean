import HigherReconstruction.DiagonalPolarCut
import HigherReconstruction.DiagonalWalkChart

/-! # Ordinary enhancement to the unmarked point of the reduced formal equation

The two MF inputs describe individual enhancements. No map between
the enhancements, the centre readings, or the graded period is fixed
by the frame. The same single-arrow Keller panel is used for both
charts and for the actual, possibly backwards-oriented, path. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open Characteristic.K Characteristic.K.HExt.Polar PointRecovery.Morita
universe u
variable {k : Type u} [Field k] [CharZero k]
  {I J I' J' : Type u} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  [Fintype J] [Fintype J']
  {X Y : World.{u,u+1} k} {i : X.O} {j : Y.O}

set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6500

abbrev closedWorld (X : World.{u,u+1} k) (i : X.O) := (X.B.full (X.G.thickOf i)).world

structure SplitFrame (P : Hoch.Panels.{u,u,u+1} k)
    (A : Split k I J) (X : World.{u,u+1} k) (i : X.O) where
  mf : Route A.normalized.chart.geometry (closedWorld X i).enhancement
  frame : A.normalized.chart.Presentation P

namespace SplitFrame
variable {P : Hoch.Panels.{u,u,u+1} k} {A : Split k I J} {B : Split k I' J'}
  (x : SplitFrame P A X i) (y : SplitFrame P B Y j)
  (sq : ∃ c : k, c*c = -1)

include x y sq in
theorem point (p : Path (closedWorld X i) (closedWorld Y j)) :
    A.normalized.Recovered B.normalized :=
  A.recover_cut B (fun _ => sq) X.B Y.B i j x.mf y.mf x.frame.keller y.frame.keller p
    (P.large.trace ((x.mf.trans p.route).trans y.mf.symm))

variable {R S : Type u} [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [IsNoetherianRing R] [IsNoetherianRing S]
  [IsLocalRing R] [IsLocalRing S]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
  [FiniteDimensional k (S ⧸ IsLocalRing.maximalIdeal S)]
  {ρ : Rep k R X.O} {σ : Rep k S Y.O}
  (g : ρ.Geometry X.G i) (g' : σ.Geometry Y.G j)

include x y sq g g' in
theorem full (p : Path X Y) :
    Nonempty (Path (closedWorld X i) (closedWorld Y j)) ∧
      A.normalized.Recovered B.normalized := by
  let q := g.restricted (B:=X.B) (B':=Y.B) g' p
  exact ⟨⟨q⟩,x.point y sq q⟩

include x y sq g g' in
theorem nested {m : X.O} {n : Y.O}
    (hx : ¬ Module.Free R (ρ.T m)) (hy : ¬ Module.Free S (σ.T n))
    (p : Path (closedWorld X m) (closedWorld Y n)) :
    Nonempty (Path (closedWorld X i) (closedWorld Y j)) ∧
      A.normalized.Recovered B.normalized := by
  let q := g.fromThick (B:=X.B) (B':=Y.B) g' hx hy p
  exact ⟨⟨q⟩,x.point y sq q⟩

#print axioms point
#print axioms full
#print axioms nested
end SplitFrame
end HigherReconstruction.Periodic.Cat

