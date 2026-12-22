import HigherReconstruction.LHUnit
import HigherReconstruction.LHReindex
import HigherReconstruction.LDWalk
import HigherReconstruction.PeifferCountBar

/-! A single ordinary strictly-unital homological transfer theorem
per vertex, independent of both arrows and of both selected charts. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 3200
variable {k : Type u} [Field k] {X Y : Live k}
open Characteristic.Unfold

/-- The geometry and comparison choices do not occur in this local
statement. The raw chart and the quotient by the literal boundaries
are the same in both directions. -/
structure Fibre (P : Coordinates X) where
  frame : Frame X
  grade : ∀ a, ∃ x : COS.H X.val (frame.wt a+1),
      frame.mark (Finsupp.single a 1) = DFinsupp.single (frame.wt a+1) x
  m : List frame.I → Letters k frame.I
  minimal : ContactDescent.Small.Minimal frame.wt m
  unit : Unital frame.wt frame.unit m
  bar : frame.d = insertionBar frame.wt m
  up : Up P frame
  down : Down P frame

/-- Named LH input only at unital dg algebras with nonzero unit
in cohomology. In particular no compatibility along a path is asked. -/
def LHInput (k : Type u) [Field k] : Prop :=
  ∀ (X : Live k) (P : Coordinates X),
   (At.boundaries X.val.W X.val.d 0).mkQ (idCycle X) ≠ 0 →
   (∀ l, ∀ a ∈ (P.raw l).support, P.w a = degree P.w l + 1) →
   P.raw [] = 0 → P.differential 1 = 0 →
   P.differential.comp P.differential = 0 →
   Unital P.w P.u P.raw →
   (∃ p : Letters k P.I →ₗ[k] k, p (Finsupp.single P.u 1) = 1 ∧
       ∀ a, P.w a ≠ -1 → p (Finsupp.single a 1) = 0) → Nonempty (Fibre P)

variable (h : LHInput k)

def chosenBasis (X : Live k) : Coordinates X := Classical.choice (coordinates_exist X)

def placed (h : LHInput k) (X : Live k) : Fibre (chosenBasis X) := by
  let P := chosenBasis X
  exact Classical.choice (h X P (unitClass X) P.raw_degree P.raw_zero P.uncurved
    P.raw_square P.raw_unit P.raw_split)

def panel (X : Live k) : Frame X := (placed h X).frame

theorem panel_unit (X : Live k) :
    (panel h X).mark (Finsupp.single (panel h X).unit 1) =
      DFinsupp.single 0 ((At.boundaries X.val.W X.val.d 0).mkQ (idCycle X)) :=
  (placed h X).down.unit_class

#print axioms Fibre
#print axioms LHInput
#print axioms chosenBasis
#print axioms placed
#print axioms panel
#print axioms panel_unit
end HigherReconstruction.HHPrimitive.Anchor.Local
end
