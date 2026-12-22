import HigherReconstruction.HHAngularCFProduct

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

variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

abbrev SlotOrders := ∀ b m : ℕ, Top b m → Graph b m

def Orders (L : SlotOrders) := ∀ b m s, edges (L b m s) = s

def term (j : Fin (b+1) → Key I) (w : Fin m → E P) (G : Graph b m) : Exterior k I :=
  ((A.volumes b m).weight G * Weight.χ k (globalPhase o j m)) •
    product P G (stock (profile j)) (exactDegree P j w) (sample o j w) (reverseSlots b m)

theorem term_eq (j : Fin (b+1) → Key I) (w : Fin m → E P) (G : Graph b m) :
    term A o P j w G = ∑ c : Colour b m I, tensor o P j w (A.volumes b m) G c := by
  rw [term,expansion,smul_sum]
  rfl

def angular (L : SlotOrders) : Grid.Table P
  | [] => 0
  | a::l => fun ws => P.basic.repr (∑ s : Top l.length ws.length,
      term A o P (b:=l.length) (a::l).get ws.get (L l.length ws.length s))

theorem angular_eq {L : SlotOrders} (h : Orders L) : angular A o P L = rows o P A.volumes := by
  funext js ws
  cases js with
  | nil => rfl
  | cons a l =>
    simp only [angular,term_eq,rows]
    rw [independent o P _ _ A _ (h _ _)]

open Grid.Sym.Power

/-- The literal normalized-angle graph construction. The product on
the zero-aerial chart appears separately: avoiding any negative-length
edge data and making the normalization on n=0 independent of τ. -/
def Taylor9 (L : SlotOrders) : Grid.Table P := fun js =>
  if js = [] then Unsuspend.μ P
  else (js.length.factorial:k)⁻¹ • rowMap (angular A o P L) js.length (polarized k js.get).val

theorem taylor9_eq {L : SlotOrders} (h : Orders L) :
    Taylor9 A o P L = Unsuspend.component A o P := by
  rw [← component_eq]
  funext js
  rw [Taylor9,U,angular_eq A o P h]

theorem literal_iff {L : SlotOrders} (h : Orders L) :
    Unsuspend.Seven (Grid.CFSource.B o k) (Taylor9 A o P L) ↔ A5 A o P := by
  rw [taylor9_eq A o P h]
  exact Unsuspend.dictionary A o P

#print axioms term_eq
#print axioms angular_eq
#print axioms taylor9_eq
#print axioms literal_iff
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
