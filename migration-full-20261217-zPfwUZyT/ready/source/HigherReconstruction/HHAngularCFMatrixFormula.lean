import HigherReconstruction.HHAngularCFMatrixCoord

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration



namespace Cross
namespace Matrix
open Grid.CFSource

variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

def sign9 (j : Fin (b+1) → Key I) (m : ℕ) : ℤ :=
  ((∑ i, (Grid.deg (j i)+1))-1) * (m:ℤ) - exchanges b m

/-- The graph term on actual ordered multilinear tensors.
The only prefactor beyond the angular weight is the sign on the
right-hand side of (9): reordering the Euler generator is internal
to the chosen basis vectors, not an extra sign in the graph rule. -/
def graph9 (j : Fin (b+1) → Key I) (w : Fin m → E P) (G : Graph b m) : Exterior k I :=
  ((A.volumes b m).weight G * Weight.χ k (sign9 j m)) •
    finish (Relabel.project o) (iterate o G (degrees j w) (reverseSlots b m) (start o P j w))

theorem graph9_eq (j : Fin (b+1) → Key I) (w : Fin m → E P) (G : Graph b m) :
    graph9 A o P j w G = term A o P j w G := by
  rw [graph9,read_original G j (realization o P) w,← mul_smul,term,
    mul_assoc,← Weight.sign_sum]
  have hz : sign9 j m + eulerMove o (profile j) = globalPhase o j m := by
    unfold sign9 globalPhase
    ring
  rw [hz]

def matrixRows (L : SlotOrders) : Grid.Table P
  | [] => 0
  | a::l => fun ws => P.basic.repr (∑ s : Top l.length ws.length,
      graph9 A o P (b:=l.length) (a::l).get ws.get (L l.length ws.length s))

theorem matrixRows_eq (L : SlotOrders) : matrixRows A o P L = angular A o P L := by
  funext js ws
  cases js <;> simp only [matrixRows,angular,graph9_eq]

open Grid.Sym.Power

/-- The polarized (9) on the original Laurent polynomial inputs. -/
def matrixComponent (L : SlotOrders) : Grid.Table P := fun js =>
  if js = [] then Unsuspend.μ P
  else (js.length.factorial:k)⁻¹ • rowMap (matrixRows A o P L) js.length (polarized k js.get).val

theorem matrixComponent_eq {L : SlotOrders} (h : Orders L) :
    matrixComponent A o P L = Unsuspend.component A o P := by
  rw [← taylor9_eq A o P h]
  funext js
  rw [matrixComponent,matrixRows_eq,Taylor9]

theorem applied {L : SlotOrders} (h : Orders L) :
    Unsuspend.Seven (Grid.CFSource.B o k) (matrixComponent A o P L) ↔ A5 A o P := by
  rw [matrixComponent_eq A o P h]
  exact Unsuspend.dictionary A o P

theorem matrix_criterion :
    (∀ L : SlotOrders, Orders L →
      Unsuspend.Seven (Grid.CFSource.B o k) (matrixComponent A o P L)) ↔ A5 A o P := by
  constructor
  · intro h
    have h₀ : Orders (fun _ _ => frame) := fun _ _ => edges_frame
    intro t ht
    exact (applied A o P h₀).mp (h _ h₀) ht
  · intro h _ hL t ht
    exact (applied A o P hL).mpr h ht

#print axioms graph9_eq
#print axioms matrixRows_eq
#print axioms matrixComponent_eq
#print axioms applied
#print axioms matrix_criterion
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
