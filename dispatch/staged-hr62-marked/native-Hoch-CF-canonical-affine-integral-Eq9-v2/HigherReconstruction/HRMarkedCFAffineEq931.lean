import HigherReconstruction.HRMarkedCFAffineWeights31
import HigherReconstruction.HHAngularCFMatrixFormula

/-! Eq. (9) on the literal positive-affine lift, with the original
normalization, chosen frame, coefficient Koszul sign and operator tensor.
The analytic substantive input remains the actual printed Eq. (7). -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open Grid.CFSource Grid.Sym.Power
open scoped BigOperators Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {k I : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {b m : ℕ}
  (A : Star.Analytic K k) (D : CFAffineLift31 K) (o : Weight.Labels I) (P : Palette k I)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def cfGaugeGraph931 (j : Fin (b+1) → Weight.Key I) (w : Fin m → E P) (G : Graph b m) : Exterior k I :=
  (cfGaugeGraphWeight31 A D G * Weight.χ k (sign9 j m)) •
    finish (Relabel.project o) (iterate o G (degrees j w) (reverseSlots b m) (start o P j w))

theorem cfGaugeGraph9_eq31 (j : Fin (b+1) → Weight.Key I) (w : Fin m → E P) (G : Graph b m) :
    cfGaugeGraph931 A D o P j w G = graph9 A o P j w G := by
  rw [cfGaugeGraph931,cfGaugeGraphWeight_eq_original31,graph9]

def cfGaugeMatrixRows31 (L : SlotOrders) : Grid.Table P
  | [] => 0
  | a::l => fun ws => P.basic.repr (∑ s : Top l.length ws.length,
      cfGaugeGraph931 A D o P (b:=l.length) (a::l).get ws.get (L l.length ws.length s))

theorem cfGaugeMatrixRows_eq31 (L : SlotOrders) :
    cfGaugeMatrixRows31 A D o P L = matrixRows A o P L := by
  funext js ws
  cases js <;> simp only [cfGaugeMatrixRows31,matrixRows,cfGaugeGraph9_eq31]

def cfGaugeMatrixComponent31 (L : SlotOrders) : Grid.Table P := fun js =>
  if js=[] then Unsuspend.μ P
  else (js.length.factorial:k)⁻¹ •
    rowMap (cfGaugeMatrixRows31 A D o P L) js.length (polarized k js.get).val

theorem cfGaugeMatrixComponent_eq31 (L : SlotOrders) :
    cfGaugeMatrixComponent31 A D o P L = matrixComponent A o P L := by
  funext js
  rw [cfGaugeMatrixComponent31,matrixComponent,cfGaugeMatrixRows_eq31]

theorem originalCF_A5_from_affineEq931
    (h : Unsuspend.Seven (Grid.CFSource.B o k) (cfGaugeMatrixComponent31 A D o P (fun _ _ => frame))) :
    Unsuspend.PropositionA5 A o P := by
  have orders : Orders (fun _ _ => frame) := fun _ _ s => edges_frame s
  rw [cfGaugeMatrixComponent_eq31,matrixComponent_eq A o P orders] at h
  unfold Unsuspend.PropositionA5
  intro n hn j hj w hw
  exact @h n hn j hj w hw

#print axioms cfGaugeGraph9_eq31
#print axioms cfGaugeMatrixComponent_eq31
#print axioms originalCF_A5_from_affineEq931
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
