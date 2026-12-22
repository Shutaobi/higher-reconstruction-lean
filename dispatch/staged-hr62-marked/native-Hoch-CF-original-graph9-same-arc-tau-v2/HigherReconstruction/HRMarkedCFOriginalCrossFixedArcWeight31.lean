import HigherReconstruction.HRMarkedCFActualArcFixedColourSwap31
import HigherReconstruction.HHAngularCFProduct

/-! The exact marked tau's finite branch recursion is the original
printed slot operator recursion on graph-factor slots. Stock and
target update are transported literally, even on zero branches. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison PolyComparison.Flow
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}
set_option maxHeartbeats 1450000

theorem cfActualArcFixedColourWeight_nil31 (P : Palette k I) (s : Axis b I → ℕ)
    (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I) :
    cfActualArcFixedColourWeight31 P s d x [] =
      if s=0 then ((vertices b m).map x).prod else 0 := by
  have h0 : Weight.χ k 0 = (1:k) := rfl
  rw [cfActualArcFixedColourWeight31,cfActualArcSites31,List.map_nil,consume,
    cfActualArcWordExponent31,h0,one_smul,cfActualArcOrderedValue_nil31]
  by_cases h : s=0
  · simp only [h,if_true,Nat.cast_one,one_smul]
  · simp only [if_neg h,Nat.cast_zero,zero_smul]

theorem cfActualArcFixedColourWeight_cons31 (P : Palette k I) (s : Axis b I → ℕ)
    (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I)
    (a : CFActualColouredArc31 b m I) (l : List (CFActualColouredArc31 b m I)) :
    cfActualArcFixedColourWeight31 P s d x (a::l) =
      (s (a.1.1,a.2):k) • Weight.χ k (cfActualArcCrossSign31 a.1 a.2 s d) •
        cfActualArcFixedColourWeight31 P (remaining s (a.1.1,a.2))
          (cfActualArcBody31 a.1 a.2 d) (cfActualArcCoord31 P a.1 a.2 x) l := by
  simp only [cfActualArcFixedColourWeight31,cfActualArcSites31,List.map_cons,consume,Nat.cast_mul,
    cfActualArcWordExponent31,Weight.sign_sum,cfActualArcOrderedValue_cons31,smul_smul]
  congr 1
  ring

omit [Fintype I] [DecidableEq I] in
theorem cfActualArcCrossSign_onSlot31 (G : Graph b m) (e : Slot b m) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    cfActualArcCrossSign31 (G.src e,G.dst e) r s d = crossing G (constant r) s d e := by
  have h := cfActualArcBody_onSlot31 G e r d
  simp only [cfActualArcCrossSign31,crossing,h,constant,dual]
  ring

def cfOriginalSlotColouredArcWord31 (G : Graph b m) :
    (l : List (Slot b m)) → (Fin l.length → Option I) → List (CFActualColouredArc31 b m I)
  | [],_ => []
  | e::l,c => ((G.src e,G.dst e),c (0 : Fin (l.length+1))) :: cfOriginalSlotColouredArcWord31 G l (fun i => c i.succ)

theorem cfOriginalCrossFixedArcWeight_read31 (P : Palette k I) (G : Graph b m)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I)
    (l : List (Slot b m)) (c : Fin l.length → Option I) :
    Cross.fixed P G s d x l c =
      cfActualArcFixedColourWeight31 P s d x (cfOriginalSlotColouredArcWord31 G l c) := by
  induction l generalizing s d x with
  | nil => exact (cfActualArcFixedColourWeight_nil31 P s d x).symm
  | cons e l ih =>
    rw [Cross.fixed,cfOriginalSlotColouredArcWord31,cfActualArcFixedColourWeight_cons31,
      ih,cfActualArcBody_onSlot31,cfActualArcCoord_onSlot31,cfActualArcCrossSign_onSlot31]

theorem cfOriginalCrossProductArcWeight_sum31 (P : Palette k I) (G : Graph b m)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (x : Inputs (Vertex b m) k I)
    (l : List (Slot b m)) :
    Cross.product P G s d x l =
      ∑ c : Fin l.length → Option I,
        cfActualArcFixedColourWeight31 P s d x (cfOriginalSlotColouredArcWord31 G l c) := by
  rw [Cross.expand]
  exact Finset.sum_congr rfl (fun c _ => cfOriginalCrossFixedArcWeight_read31 P G s d x l c)

#print axioms cfActualArcFixedColourWeight_nil31
#print axioms cfActualArcFixedColourWeight_cons31
#print axioms cfActualArcCrossSign_onSlot31
#print axioms cfOriginalCrossFixedArcWeight_read31
#print axioms cfOriginalCrossProductArcWeight_sum31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
