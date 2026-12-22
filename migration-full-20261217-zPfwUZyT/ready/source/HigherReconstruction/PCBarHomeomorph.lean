import HigherReconstruction.PCBarTopology
import HigherReconstruction.PCBarCompare

/-!
# Rebalancing is a homeomorphism of the completed tensors

A fiber over a pair of finite open quotients is calculated from the
module-valued coefficient array. No uniform topology on an infinite
product is used. The inverse map is continuous at every open pair, not
only along the chosen cofinal sequence.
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

variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)]
  [IsAdicComplete I R]

attribute [local instance] lastModule scalarOrdinary scalarCompleted finiteLabels

abbrev ringTop (q : ℕ) : TopologicalSpace (CompletedR k R N M I q) :=
  completedTopology (prodBasis I (coordinatesR k R N I q) (arrival k R N I q)) (adicBasis I M)
abbrev fieldTop (q : ℕ) : TopologicalSpace (TwoK k R N M I q) :=
  completedTopology (leftChart k R N I q).basis (moduleChart k R M I).basis
abbrev levelTop (q : ℕ) : TopologicalSpace (TwoLimit k R N M I q) :=
  Chart.limitTopology (leftChart k R N I q) (moduleChart k R M I)
abbrev sq (q n : ℕ) :=
  square I (coordinatesR k R N I q) (arrival k R N I q) M n

def bridge (q n : ℕ) :
    Jet (sq k R N M I q n) ≃+ (Left k R N I q n ⊗[k] ModuleQuot R M I n) :=
  (squareEquiv I (coordinatesR k R N I q) (arrival k R N I q) M n).toAddEquiv.trans
    (tensorCoord (Y:=ModuleQuot R M I) (leftStep k R N I q) (leftStep_surjective k R N I q)
      n).symm.toAddEquiv

variable [IsAdicComplete I M] [Module.FinitePresentation R M]

theorem bridge_eval (q n : ℕ) (x : CompletedR k R N M I q) :
    (completedTwo k R N M I q x).val n = bridge k R N M I q n (x.val (sq k R N M I q n)) := by
  obtain ⟨z,rfl⟩ := (completion_bijective I (coordinatesR k R N I q) (arrival k R N I q) M).2 x
  change (completedTwo k R N M I q (fill k R N M I q z)).val n = _
  rw [on_ordinary]
  apply (product_level k R N M I q n _ _).mpr
  intro c
  rw [ordinaryTwo_product]
  have h := squareEquiv_proj I (coordinatesR k R N I q) (arrival k R N I q) M z n c
  refine h.symm.trans ?_
  exact congrFun ((tensorCoord (Y:=ModuleQuot R M I) (leftStep k R N I q)
    (leftStep_surjective k R N I q) n).apply_symm_apply
    (squareEquiv I (coordinatesR k R N I q) (arrival k R N I q) M n
      (proj (sq k R N M I q n) z))).symm c

theorem bridge_inverse (q : ℕ) (x : TwoLimit k R N M I q)
    {a : Pair (prodBasis I (coordinatesR k R N I q) (arrival k R N I q)) (adicBasis I M)}
    {n : ℕ} (h : sq k R N M I q n ≤ a) :
    ((completedTwo k R N M I q).symm x).val a = down h ((bridge k R N M I q n).symm (x.val n)) := by
  let y := (completedTwo k R N M I q).symm x
  have he : bridge k R N M I q n (y.val (sq k R N M I q n)) = x.val n :=
    (bridge_eval k R N M I q n y).symm.trans
      (congrArg (fun z : TwoLimit k R N M I q => z.val n) ((completedTwo k R N M I q).apply_symm_apply x))
  exact (y.property _ _ h).symm.trans (congrArg (down h) ((bridge k R N M I q n).eq_symm_apply.mpr he))

theorem bridge_continuous (q : ℕ) :
    @Continuous _ _ (ringTop k R N M I q) (levelTop k R N M I q) (completedTwo k R N M I q) :=
  point_factor _ _ _ (fun n => ⟨sq k R N M I q n,bridge k R N M I q n,bridge_eval k R N M I q n⟩)

theorem bridge_inverse_continuous (q : ℕ) :
    @Continuous _ _ (levelTop k R N M I q) (ringTop k R N M I q) (completedTwo k R N M I q).symm := by
  apply point_factor
  intro a
  obtain ⟨n,h⟩ := cofinal _ _ a
  exact ⟨n,fun v => down h ((bridge k R N M I q n).symm v),fun x => bridge_inverse k R N M I q x h⟩

theorem rebalance_continuous (q : ℕ) :
    @Continuous _ _ (ringTop k R N M I q) (fieldTop k R N M I q) (rebalance k R N M I q) := by
  letI := ringTop k R N M I q
  letI := levelTop k R N M I q
  letI := fieldTop k R N M I q
  exact (Chart.inverse_continuous (leftChart k R N I q) (moduleChart k R M I)).comp
    (bridge_continuous k R N M I q)

theorem rebalance_inverse_continuous (q : ℕ) :
    @Continuous _ _ (fieldTop k R N M I q) (ringTop k R N M I q) (rebalance k R N M I q).symm := by
  letI := ringTop k R N M I q
  letI := levelTop k R N M I q
  letI := fieldTop k R N M I q
  exact (bridge_inverse_continuous k R N M I q).comp
    (Chart.limit_continuous (leftChart k R N I q) (moduleChart k R M I))

#print axioms bridge_eval
#print axioms bridge_inverse
#print axioms rebalance_continuous
#print axioms rebalance_inverse_continuous
end HigherReconstruction.PCTensor.Bar

