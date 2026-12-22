import HigherReconstruction.HHAngularCFIntrinsicSource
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
namespace Intrinsic
open Grid.Sym Grid.Sym.Power Grid.Sym.Power.Slice
open Unsuspend (susp ordinaryBrace gersten)


def afterLowerAt (R : Grid.Table P) (o : Weight.Labels I) (n b : ℕ)
    (h : n = 2+b) : Inv k I n →ₗ[k] Arrays P := by
  subst n
  exact (Grid.Sym.Power.evaluate R (1+b)).comp (lowering k o b)

def afterLower (R : Grid.Table P) (o : Weight.Labels I) (n : ℕ) :
    Inv k I n →ₗ[k] Arrays P :=
  if _h : 2 ≤ n then afterLowerAt R o n (n-2) (by omega) else 0

theorem afterLowerAt_eq (R : Grid.Table P) (o : Weight.Labels I)
    (n b : ℕ) (h : n = 2+b) (hw : 1 < W) :
    afterLowerAt R o n b h = -insertAt hw R o n b h := by
  subst n
  apply LinearMap.ext
  intro z
  simp only [afterLowerAt,insertAt,lower_neg _ _ _ hw,LinearMap.comp_apply,
    LinearMap.smul_apply,map_smul,neg_one_smul,LinearMap.neg_apply]

theorem afterLower_eq (R : Grid.Table P) (o : Weight.Labels I) (n : ℕ) :
    afterLower R o n = sourceRead R o n := by
  unfold afterLower sourceRead Grid.Sym.Power.Slice.ordinary Grid.Sym.Power.Slice.sourceRead
  split
  · exact afterLowerAt_eq _ _ _ _ _ _
  · simp

/-- Equation (7) with actual binary deconcatenation and insertion. The
degree-zero graph (ordinary product) is an input to the two-block output.
This is the restriction to the real polynomial generators and their
signed invariant tensors, not to arbitrary negative Laurent powers. -/
def Equation7 (R : Grid.Table P) (o : Weight.Labels I) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ z : Inv k I n, Supported (fun j => 0 ≤ j.r) z →
    ∀ w : List (E P), (∀ x ∈ w,0 ≤ x.2) →
    Norm.Q₂ (target P) (symmetry P) (pairMap R n z) w = afterLower R o n z w

theorem eq7_iff (R : Grid.Table P) (o : Weight.Labels I) :
    Equation7 R o ↔ Seven R o := by
  simp only [Equation7,Seven,targetRead,LinearMap.comp_apply,afterLower_eq]

variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

theorem proposition {L : SlotOrders} (h : Orders L) :
    Equation7 (measured A o P L) o ↔ Unsuspend.PropositionA5 A o P := by
  rw [eq7_iff,polarization,mean,matrixComponent_eq A o P h]
  rfl

theorem selected {L : SlotOrders} (h : Orders L) :
    Equation7 (measured A o P L) o ↔ A5 A o P :=
  (proposition A o P h).trans (Unsuspend.dictionary A o P)

theorem unit_row (L : SlotOrders) :
    measured A o P L [] = Unsuspend.μ P := by simp [measured]

#print axioms afterLowerAt_eq
#print axioms afterLower_eq
#print axioms eq7_iff
#print axioms proposition
#print axioms selected
#print axioms unit_row
end Intrinsic
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
