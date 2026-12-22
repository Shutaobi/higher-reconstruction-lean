import HigherReconstruction.PCJetLimit
import HigherReconstruction.CompletedBarAdicProducts

/-!
# Field-completed tensors give the simultaneous bar jet towers

The one-sided term of index q+1 is obtained from the term of index q
by a genuine completed tensor over k with R. The two-sided term is
the same operation with M. These are not assertions about an R-tensor.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarSplitCoordinates
open scoped TensorProduct
universe u
variable (k R N M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
variable (I : Ideal R)

def ringChart : Chart k R (RingQuot R I) where
  cut n := (ringMk k R I n).toLinearMap
  step := rStep k R I
  onto := ringMk_surj k R I
  natural _ _ := rfl

def kStepM (n : ℕ) : ModuleQuot R M I (n+1) →ₗ[k] ModuleQuot R M I n :=
  moduleDown k R M I (Nat.le_succ n)

def moduleChart : Chart k M (ModuleQuot R M I) where
  cut := moduleMk k R M I
  step := kStepM k R M I
  onto := moduleMk_surj k R M I
  natural _ _ := rfl

theorem reduction_surj (q i : ℕ) :
    Function.Surjective (mapTerm (quotientArrow k R N I i) q) := by
  induction q with
  | zero => exact moduleMk_surj k R N I i
  | succ q ih => exact TensorProduct.map_surjective ih (ringMk_surj k R I i)

theorem eval_surj (q i : ℕ) :
    Function.Surjective ((adicTower k R N I).eval q i) := by
  intro x
  obtain ⟨y,hy⟩ := reduction_surj k R N I q i x
  exact ⟨CompletedBarAdicTower.compare k R N I q y,hy⟩

def leftChart (q : ℕ) : Chart k (Complete k R N I q) (Left k R N I q) where
  cut := (adicTower k R N I).eval q
  step := leftStep k R N I q
  onto := eval_surj k R N I q
  natural n x := x.property n

abbrev OneK (q : ℕ) :=
  Completed (leftChart k R N I q).basis (ringChart k R I).basis

abbrev TwoK (q : ℕ) :=
  Completed (leftChart k R N I q).basis (moduleChart k R M I).basis

abbrev TwoLimit (q : ℕ) :=
  Chart.TensorLimit (leftChart k R N I q) (moduleChart k R M I)

def oneEquiv (q : ℕ) : OneK k R N I q ≃ₗ[k] Complete k R N I (q+1) :=
  Chart.limitEquiv (leftChart k R N I q) (ringChart k R I)

def twoEquiv (q : ℕ) : TwoK k R N M I q ≃ₗ[k] TwoLimit k R N M I q :=
  Chart.limitEquiv (leftChart k R N I q) (moduleChart k R M I)

theorem oneEquiv_tmul (q n : ℕ) (x : Complete k R N I q) (r : R) :
    (oneEquiv k R N I q (canonical (leftChart k R N I q).basis (ringChart k R I).basis
      (x ⊗ₜ[k] r))).val n = x.val n ⊗ₜ[k] ringMk k R I n r :=
  Chart.limitEquiv_canonical (leftChart k R N I q) (ringChart k R I) n (x ⊗ₜ[k] r)

theorem twoEquiv_tmul (q n : ℕ) (x : Complete k R N I q) (m : M) :
    (twoEquiv k R N M I q (canonical (leftChart k R N I q).basis (moduleChart k R M I).basis
      (x ⊗ₜ[k] m))).val n = x.val n ⊗ₜ[k] moduleMk k R M I n m :=
  Chart.limitEquiv_canonical (leftChart k R N I q) (moduleChart k R M I) n (x ⊗ₜ[k] m)

#print axioms reduction_surj
#print axioms eval_surj
#print axioms oneEquiv
#print axioms twoEquiv
#print axioms oneEquiv_tmul
#print axioms twoEquiv_tmul
end HigherReconstruction.PCTensor.Bar

