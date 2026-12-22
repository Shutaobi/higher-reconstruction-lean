import HigherReconstruction.HRMarkedCFOriginalCrossFixedArcWeight31
import HigherReconstruction.HRMarkedCFActualFactorSlots31
import HigherReconstruction.HHAngularCFMatrixFormula

/-! Identify the literal colours on each actual top graph factor
with the same arc word at the marked boundary, not just an abstract
finite colour set. The published original Eq.(9) is thereby read
with those exact child colour carriers. The ground factor has its
actual empty word and is never upgraded to a fake graph. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow
open scoped BigOperators Classical
universe z
variable {I : Type} {a n b m : ℕ}

def cfActualFactorColourArcWord31 (T : Factor a n) (c : T.Axis → Option I) :
    List ((Fin a × (Fin a ⊕ Fin n)) × Option I) :=
  (cfActualFactorSlots31 T).map fun i => (T.edge i,c i)

theorem cfActualFactorColourArcWord_ground31 (c : Factor.ground.Axis → Option I) :
    cfActualFactorColourArcWord31 Factor.ground c = [] := rfl

theorem cfOriginalSlotColouredArcWord_ofColour31 (G : Graph b m) (c : Colour b m I)
    (l : List (Slot b m)) :
    cfOriginalSlotColouredArcWord31 G l (c ∘ l.get) =
      l.map (fun e => ((G.src e,G.dst e),c e)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change ((G.src e,G.dst e),c e) :: cfOriginalSlotColouredArcWord31 G l (c ∘ l.get) =
      ((G.src e,G.dst e),c e) :: l.map (fun e => ((G.src e,G.dst e),c e))
    rw [ih]

variable {k : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 1600000

theorem cfOriginalCrossRunActualFactor_read31 (P : Palette k I) (G : Graph b m)
    (c : Colour b m I) (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I) :
    Cross.run P G c s d x (reverseSlots b m) =
      cfActualArcFixedColourWeight31 P s d x (cfActualFactorColourArcWord31 (Factor.graph G) c) := by
  rw [← Cross.evaluate,cfOriginalCrossFixedArcWeight_read31,cfOriginalSlotColouredArcWord_ofColour31]
  rfl

theorem cfOriginalTopGraph9_factorColourSum31 (A : Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (j : Fin (b+1) → Weight.Key I)
    (w : Fin m → HigherReconstruction.OddRoof.Taylor.Prism.E P) (G : Graph b m) :
    Cross.Matrix.graph9 A o P j w G =
      ((A.volumes b m).weight G * Weight.χ k (sign9 j m + eulerMove o (profile j))) •
        (∑ c : Colour b m I,
          cfActualArcFixedColourWeight31 P (stock (profile j)) (exactDegree P j w) (sample o j w)
            (cfActualFactorColourArcWord31 (Factor.graph G) c)) := by
  rw [graph9,read_original G j (realization o P) w,Cross.expansion,← mul_smul,mul_assoc,← Weight.sign_sum]
  congr 1
  exact Finset.sum_congr rfl (fun c _ => cfOriginalCrossRunActualFactor_read31 P G c _ _ _)

#print axioms cfActualFactorColourArcWord_ground31
#print axioms cfOriginalSlotColouredArcWord_ofColour31
#print axioms cfOriginalCrossRunActualFactor_read31
#print axioms cfOriginalTopGraph9_factorColourSum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
