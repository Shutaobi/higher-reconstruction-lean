import HigherReconstruction.HRMarkedCFActualFactorVertices31
import HigherReconstruction.HRMarkedCFActualFactorIncomingSlots31

/-! The original coefficient operator on an actual factor of a selected
CF face, with the genuine two-ground operator (multiplication) in the
zero-aerial case, not an auxiliary dummy graph. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {a b m : ℕ}

def cfActualFactorColourList31 (T : Factor a m) (c : T.Axis → Option I)
    (v : Fin a ⊕ Fin m) : List (Option I) :=
  (cfActualFactorIncomingSlots31 T v).map c

def cfActualFactorTargetRead31 (P : Palette k I) (T : Factor a m) (c : T.Axis → Option I)
    (x : Inputs (Fin a ⊕ Fin m) k I) (v : Fin a ⊕ Fin m) : Exterior k I :=
  Laurent.incoming P (x v) ((cfActualFactorColourList31 T c v).map (fun r => (flag r).hit k))

def cfActualFactorValues31 (P : Palette k I) (T : Factor a m) (c : T.Axis → Option I)
    (x : Inputs (Fin a ⊕ Fin m) k I) : Exterior k I :=
  ((cfActualFactorVertices31 a m).map (cfActualFactorTargetRead31 P T c x)).prod

theorem cfActualFactorValues_index31 (P : Palette k I) (T : Factor a m)
    (c : T.Axis → Option I) (x : Inputs (Fin a ⊕ Fin m) k I) :
    cfActualFactorValues31 P T c x =
      (List.ofFn (cfActualFactorTargetRead31 P T c x ∘ (finSumFinEquiv (m:=a) (n:=m)).symm)).prod := by
  rw [cfActualFactorValues31,cfActualFactorVertices_index31,List.map_ofFn]

theorem cfActualFactorValues_graph31 (P : Palette k I) (G : Graph b m) (c : Colour b m I)
    (x : Inputs (Vertex b m) k I) :
    cfActualFactorValues31 P (Factor.graph G) c x = Cross.values P G c x (reverseSlots b m) := by
  rw [cfActualCrossValues_targetRead31]
  rfl

theorem cfActualFactorValues_ground31 (P : Palette k I) (c : Factor.ground.Axis → Option I)
    (x : Inputs (Fin 0 ⊕ Fin 2) k I) :
    cfActualFactorValues31 P Factor.ground c x = x (.inr 0) * x (.inr 1) := by
  have hv : cfActualFactorVertices31 0 2 = [Sum.inr 0,Sum.inr 1] := rfl
  rw [cfActualFactorValues31,hv]
  change x (.inr 0) * (x (.inr 1) * 1) = _
  rw [mul_one]

#print axioms cfActualFactorValues_index31
#print axioms cfActualFactorValues_graph31
#print axioms cfActualFactorValues_ground31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
