import HigherReconstruction.PCBarCharts
import HigherReconstruction.PCProductIso

/-!
# The field-completed two-sided term in compatible product coordinates

The index is the SAME split basis in the left factor as that of the
one-sided completed bar. The coordinate formula recovers each finite
truncation and distinguishes the two module actions in the last slot.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.CompletedBarSplitCoordinates
open scoped TensorProduct
universe u
variable (k R N M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
variable (I : Ideal R)

def act (n : ℕ) (y : M) : RingQuot R I n →ₗ[k] ModuleQuot R M I n :=
  (LinearMap.toSpanSingleton (RingQuot R I n) (ModuleQuot R M I n) (moduleMk k R M I n y)).restrictScalars k

theorem act_mk (n : ℕ) (y : M) (r : R) :
    act k R M I n y (ringMk k R I n r) = moduleMk k R M I n (r • y) :=
  (mk_action k R M I n r y).symm

def lastSlot (q n : ℕ) (y : M) :
    Left k R N I (q+1) n →ₗ[k] Left k R N I q n ⊗[k] ModuleQuot R M I n :=
  (act k R M I n y).lTensor (Left k R N I q n)

theorem lastSlot_tmul (q n : ℕ) (y : M) (x : Left k R N I q n) (r : R) :
    lastSlot k R N M I q n y (x ⊗ₜ[k] ringMk k R I n r) =
      x ⊗ₜ[k] moduleMk k R M I n (r • y) := by
  rw [lastSlot,LinearMap.lTensor_tmul,act_mk]

variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)]

abbrev arrival (q : ℕ) : ProductIndex k R N I q → ℕ :=
  birth (NewIndex (leftStep k R N I q))

theorem visible_finite (q n : ℕ) : Finite (Seen (arrival k R N I q) n) :=
  atFinite (NewIndex (leftStep k R N I q)) n

theorem coord_last (q n : ℕ) (x : Left k R N I (q+1) n) (y : M)
    (c : Visible (leftStep k R N I q) n) :
    tensorCoord (Y:=ModuleQuot R M I) (leftStep k R N I q) (leftStep_surjective k R N I q) n
      (lastSlot k R N M I q n y x) c =
    act k R M I n y
      (tensorCoord (Y:=RingQuot R I) (leftStep k R N I q) (leftStep_surjective k R N I q) n x c) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x r => rw [lastSlot,LinearMap.lTensor_tmul,tensorCoord_tmul,tensorCoord_tmul,map_smul]
  | add _ _ hx hy => simp only [map_add,Pi.add_apply,hx,hy]

variable [IsAdicComplete I M]

def twoProduct (q : ℕ) : TwoLimit k R N M I q ≃ₗ[k] (ProductIndex k R N I q → M) :=
  tensorLimitProduct (leftStep k R N I q) (leftStep_surjective k R N I q) (kStepM k R M I)
    ≪≫ₗ LinearEquiv.piCongrRight (fun _ => (completeAugmentation k R M I).symm)

theorem twoSeen (q n : ℕ) (x : TwoLimit k R N M I q)
    (c : Visible (leftStep k R N I q) n) :
    moduleMk k R M I n ((twoProduct k R N M I q x) c.val) =
      tensorCoord (Y := ModuleQuot R M I) (leftStep k R N I q) (leftStep_surjective k R N I q)
        n (x.val n) c := by
  let z := tensorLimitProduct (leftStep k R N I q) (leftStep_surjective k R N I q)
    (kStepM k R M I) x
  have h := congrArg (fun v : Complete k R M I 0 => v.val n)
    ((completeAugmentation k R M I).apply_symm_apply (z c.val))
  exact h.trans (tensorLimitProduct_seen (leftStep k R N I q) (leftStep_surjective k R N I q)
    (kStepM k R M I) x n c)

theorem product_level (q n : ℕ) (x : TwoLimit k R N M I q) (v : Left k R N I q n ⊗[k] ModuleQuot R M I n) :
    x.val n = v ↔ ∀ c : Visible (leftStep k R N I q) n,
      moduleMk k R M I n ((twoProduct k R N M I q x) c.val) =
        tensorCoord (Y:=ModuleQuot R M I) (leftStep k R N I q) (leftStep_surjective k R N I q) n v c := by
  constructor
  · rintro rfl; exact twoSeen k R N M I q n x
  · intro h
    apply (tensorCoord (Y:=ModuleQuot R M I) (leftStep k R N I q) (leftStep_surjective k R N I q) n).injective
    exact funext fun c => (twoSeen k R N M I q n x c).symm.trans (h c)

#print axioms act_mk
#print axioms coord_last
#print axioms twoProduct
#print axioms twoSeen
#print axioms product_level
end HigherReconstruction.PCTensor.Bar

