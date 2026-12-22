import HigherReconstruction.PeifferMarkedFullUnmarkedBKSVacuumKernel31
import HigherReconstruction.PeifferLiteralTaylorBKSClassRead31

/-! Apply the chosen old coefficient field, in its exact original vacuum
coefficient evaluation, to the already compared kernel elements. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open HHPrimitive HHBarMap HHBarMap.DGSide PeifferLinear PeifferBridge TwoTerm
open FiniteQuotient FiniteQuotient.Standard ResidueDual ResidueDual.Series
universe u

open D5Contact.Formal.Geometry
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  {P : Pack k W.words.fragment.H0} (p : Represents W P)

def literalFullCubicCoordinateValue31
    (t : (balanced W).Choice) (x y z : W.words.fragment.H0) : Omega k P.R :=
  (p.coefficient t).e ((fullHminus W).symm
    (markedFullCycleClass31 W (-1) (markedFullSameChoiceCubicCycle31 W t x y z)))

theorem literalFullCubicCoordinateValue_vacuum31
    (t : (balanced W).Choice) (x y z : W.words.fragment.H0)
    (q : W.piece 1) (hq : W.d q.val = 0)
    (hs : literalRawSignedBKSProjection31 W t x y z q.val) :
    literalFullCubicCoordinateValue31 W p t x y z = literal_vacuum_value31 W p q hq := by
  let v := W.words.fragment.projectCycles (actualVacuumCycle W q hq)
  have h := literalFullCubic_vacuumKernel31 W t x y z q hq hs
  calc
    literalFullCubicCoordinateValue31 W p t x y z = (p.coefficient t).e
        ((fullHminus W).symm
          (markedFullCycleClass31 W (-1) (markedFullSameChoiceCubicCycle31 W t x y z))) := rfl
    _ = (p.coefficient t).e v := congrArg (fun u => (p.coefficient t).e u) h
    _ = p.e (D5Contact.Formal.Geometry.BarRead.negative W v) := rfl
    _ = literal_vacuum_value31 W p q hq := congrArg p.e (actualVacuumCycle_exact W q hq).2.2

#print axioms literalFullCubicCoordinateValue_vacuum31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
