import HigherReconstruction.PCBarProduct

/-!
# The two-sided comparison, with its coefficient-level formula

The completed tensor over R and the completed tensor over k have different
index categories of quotient pairs. The equivalence below is the map
induced by acting on the final coefficient. This is proved after every
simultaneous reduction, including the reductions of ordinary tensors.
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


section Restrict
variable {U V : Type u} [AddCommGroup U] [AddCommGroup V]
  [Module R U] [Module R V] [Module k V] [IsScalarTower k R V]

def overField (e : U ≃ₗ[R] V) :
    letI := Module.compHom U (algebraMap k R)
    U ≃ₗ[k] V := by
  letI := Module.compHom U (algebraMap k R)
  exact { toAddEquiv := e.toAddEquiv
          map_smul' c x := (map_smul e (algebraMap k R c) x).trans (algebraMap_smul _ _ _) }
end Restrict

variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)]
  [IsAdicComplete I R]

local instance lastModule (q : ℕ) : Module R (Complete k R N I (q+1)) :=
  positiveModule k R N I q

abbrev coordinatesR (q : ℕ) : Complete k R N I (q+1) ≃ₗ[R] (ProductIndex k R N I q → R) :=
  productEquivR k R N I q

abbrev OverR (q : ℕ) := Complete k R N I (q+1) ⊗[R] M
abbrev CompletedR (q : ℕ) := Finished I (coordinatesR k R N I q) (arrival k R N I q) M

local instance scalarOrdinary (q : ℕ) : Module k (OverR k R N M I q) :=
  Module.compHom _ (algebraMap k R)
local instance scalarCompleted (q : ℕ) : Module k (CompletedR k R N M I q) :=
  Module.compHom _ (algebraMap k R)
local instance finiteLabels (q n : ℕ) : Finite (Seen (arrival k R N I q) n) :=
  visible_finite k R N I q n

abbrev fill (q : ℕ) : OverR k R N M I q →ₗ[R] CompletedR k R N M I q :=
  completion I (coordinatesR k R N I q) (arrival k R N I q) M

variable [IsAdicComplete I M] [Module.FinitePresentation R M]

set_option maxHeartbeats 550000

def ordinaryTwo (q : ℕ) : OverR k R N M I q ≃ₗ[k] TwoLimit k R N M I q :=
  overField k R (U:=OverR k R N M I q) (V:=ProductIndex k R N I q → M) (ordinary (coordinatesR k R N I q) M) ≪≫ₗ (twoProduct k R N M I q).symm

def completedTwo (q : ℕ) : CompletedR k R N M I q ≃ₗ[k] TwoLimit k R N M I q :=
  overField k R (productEquiv I (coordinatesR k R N I q) (arrival k R N I q) M) ≪≫ₗ
    (twoProduct k R N M I q).symm

theorem on_ordinary (q : ℕ) (x : OverR k R N M I q) :
    completedTwo k R N M I q (fill k R N M I q x) = ordinaryTwo k R N M I q x :=
  congrArg (twoProduct k R N M I q).symm
    (productEquiv_canonical I (coordinatesR k R N I q) (arrival k R N I q) M x)

theorem ordinaryTwo_product (q : ℕ) (x : OverR k R N M I q) :
    twoProduct k R N M I q (ordinaryTwo k R N M I q x) = ordinary (coordinatesR k R N I q) M x :=
  (twoProduct k R N M I q).apply_symm_apply (ordinary (coordinatesR k R N I q) M x)

theorem ordinaryTwo_tmul (q n : ℕ) (x : Complete k R N I (q+1)) (y : M) :
    (ordinaryTwo k R N M I q (x ⊗ₜ[R] y)).val n = lastSlot k R N M I q n y (x.val n) := by
  apply (product_level k R N M I q n _ _).mpr
  intro c
  rw [ordinaryTwo_product,ordinary_tmul,coord_last,← positiveSeen k R N I q n x c,act_mk]
  rfl

theorem ordinaryTwo_compare (q n : ℕ) (x : Term k R N q) (r : R) (y : M) :
    (ordinaryTwo k R N M I q
      (CompletedBarAdicTower.compare k R N I (q+1) (x ⊗ₜ[k] r) ⊗ₜ[R] y)).val n =
    mapTerm (quotientArrow k R N I n) q x ⊗ₜ[k] moduleMk k R M I n (r • y) := by
  rw [ordinaryTwo_tmul]
  exact lastSlot_tmul k R N M I q n y _ r

def rebalance (q : ℕ) : CompletedR k R N M I q ≃ₗ[k] TwoK k R N M I q :=
  completedTwo k R N M I q ≪≫ₗ (twoEquiv k R N M I q).symm

theorem rebalance_tmul (q : ℕ) (x : Complete k R N I q) (r : R) (y : M) :
    rebalance k R N M I q
      (fill k R N M I q
        (oneEquiv k R N I q (canonical (leftChart k R N I q).basis (ringChart k R I).basis
          (x ⊗ₜ[k] r)) ⊗ₜ[R] y)) =
    canonical (leftChart k R N I q).basis (moduleChart k R M I).basis
      (x ⊗ₜ[k] (r • y)) := by
  apply (twoEquiv k R N M I q).injective
  have he (u : OverR k R N M I q) :
      twoEquiv k R N M I q (rebalance k R N M I q (fill k R N M I q u)) = ordinaryTwo k R N M I q u :=
    ((twoEquiv k R N M I q).apply_symm_apply (completedTwo k R N M I q (fill k R N M I q u))).trans
      (on_ordinary k R N M I q u)
  rw [he]
  apply Subtype.ext
  funext n
  rw [ordinaryTwo_tmul,oneEquiv_tmul,lastSlot_tmul,twoEquiv_tmul]

#print axioms ordinaryTwo
#print axioms completedTwo
#print axioms on_ordinary
#print axioms ordinaryTwo_tmul
#print axioms ordinaryTwo_compare
#print axioms rebalance_tmul
end HigherReconstruction.PCTensor.Bar

