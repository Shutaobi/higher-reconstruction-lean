import HigherReconstruction.HRMarkedCFPrintedAngleRows31
import HigherReconstruction.DiagonalAngularStarAnalytic

/-! Name the remaining analytic statement on the exact oriented
density, without asserting that an arbitrary analytic package is
Lebesgue integration or using the b=0 normalization on b>0 stars. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

universe z
variable {K : Type z} [Field K] [LinearOrder K] {k : Type} [Field k] {b m : ℕ}

def printedCFDensity31 (G : Graph b m) (x : OpenChart K b m) : K :=
  (Matrix.of (fun e j =>
    printedCFAngleForm31 x.val (Pi.single j 1) (G.src e) (G.dst e))).det

theorem printedCFDensity_eq_original31 (G : Graph b m) (x : OpenChart K b m) :
    printedCFDensity31 G x = (G.rows x.val).det := by
  unfold printedCFDensity31
  rw [printedCFAngleRows_eq31]

theorem originalCFWeight_printed_chart31 (A : Star.Analytic K k) (G : Graph b m) :
    (A.volumes b m).weight G =
      A.scalar (A.chart b m (printedCFDensity31 G) / A.τ ^ Fintype.card (Slot b m)) := by
  have e : (fun x : OpenChart K b m => (G.rows x.val).det) = printedCFDensity31 G :=
    funext fun x => (printedCFDensity_eq_original31 G x).symm
  change A.scalar (A.chart b m (fun x : OpenChart K b m => (G.rows x.val).det) /
    A.τ ^ Fintype.card (Slot b m)) = _
  rw [e]

#print axioms printedCFDensity_eq_original31
#print axioms originalCFWeight_printed_chart31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
