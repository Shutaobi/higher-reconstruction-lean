import HigherReconstruction.HHPrimitiveChartAction
import HigherReconstruction.HHPrimitiveCoordinates
import HigherReconstruction.HHPrimitiveEvaluation
import HigherReconstruction.HHPrimitiveJoint

/-!
# §4: populate the existing Critical.Realization on the actual bar

All the fields, including the joint coordinate cover, the lift action,
and its unary effect against the genuine family of simple projections,
are constructed. The supplied charts are on the actual cocycle image
and actual precomposition, and are constructed in the next module.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarStageRestriction
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.BarConcreteLifting
  HigherReconstruction.HHBarMap HigherReconstruction.HHArityCone
  HigherReconstruction.Spine HigherReconstruction.Spine.Critical
open scoped TensorProduct

universe u v
variable {k R C A B G : Type u} [Field k] [Ring R] [Algebra k R]
  {M : Model k A R} {h : B → ℤ} {q : ℤ} {n : Arrays k B B} {f : Arrays k A B} {u' : B}
  [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k h q)] [IsScalarTower k (Env k R) (Top k h q)]

namespace StageData
variable (s : StageData M h q n f u') (a₁ : SourceActions M q)
  (a₂ : PulledActions (h := h) (q := q) M n f)
  (c : StrictLifts M.g h q M.u M.m n f u')
  {ι : Type u} [Fintype ι] (F : ι → Type u)
  [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)] [∀ i, Module (Env k R) (F i)]
  [∀ i, IsScalarTower k (Env k R) (F i)]
  [∀ i, FiniteDimensional k (F i)] [∀ i, IsSimpleModule (Env k R) (F i)]

abbrev simpleChart (T : Type u) [AddCommGroup T] [Module k T] [Module (Env k R) T]
    [IsScalarTower k (Env k R) T] :=
  Charts (k := k) (U := Top k h q →ₗ[Env k R] T)
    (W := Top k M.g q →ₗ[Env k R] T)
    (Z := LinearMap.ker (d M (actions k R T) (-q)))
    (LinearMap.lcomp k T (s.layerMap a₁ a₂ c))
    (evalCycles (M := M) (q := q) (X := T) a₁ s.minimal s.deep)

abbrev Atlas := ∀ i : ι, s.simpleChart a₁ a₂ c (F i)

variable {F} (χ : s.Atlas a₁ a₂ c F)

abbrev projections (i : ι) (j : Fin (χ i).m ⊕ Fin (χ i).r) :
    Top k h q →ₗ[Env k R] F i :=
  (χ i).source (projectionBasis k (χ i).m (χ i).r j)

abbrev labelledTop := joint (s.projections a₁ a₂ c χ)

variable (eig : EigenInput k)
  (distinct : ∀ i j, i ≠ j → ¬ Nonempty (F i ≃ₗ[Env k R] F j))

include eig distinct in
theorem labelledTop_onto : Function.Surjective (s.labelledTop a₁ a₂ c χ) :=
  joint_onto eig distinct _ fun i =>
    (projectionBasis k (χ i).m (χ i).r).linearIndependent.map'
      (χ i).source.toLinearMap (LinearMap.ker_eq_bot.mpr (χ i).source.injective)

def translate (z : cochains k (Top k h q) M.g M.u (-q))
    (hz : d M (actions k R (Top k h q)) (-q) z = 0) :
    StrictLifts M.g h q M.u M.m n f u' :=
  ⟨c.val + coords (M := M) z, (s.translated_iff (pulled_ends s a₂) _ c.property z).mpr hz⟩

include s a₁ a₂ c in
/-- Equality of actual enveloping-linear maps on the full layer. -/
theorem projection_change {T : Type u} [AddCommGroup T] [Module k T] [Module (Env k R) T]
    [IsScalarTower k (Env k R) T] (e : Top k h q →ₗ[Env k R] T)
    (z : cochains k (Top k h q) M.g M.u (-q))
    (hz : d M (actions k R (Top k h q)) (-q) z = 0)
    (he : d M (actions k R T) (-q) (post M.g M.u (-q) (e.restrictScalars k) z) = 0) :
    e.comp (s.layerMap a₁ a₂ (s.translate a₂ c z hz)) =
      e.comp (s.layerMap a₁ a₂ c) +
        evalCycles a₁ s.minimal s.deep
          ⟨post M.g M.u (-q) (e.restrictScalars k) z,LinearMap.mem_ker.mpr he⟩ := by
  apply LinearMap.ext
  intro x
  change e (topUnary q (s.translate a₂ c z hz).property.grade x) =
    e (topUnary q c.property.grade x) + e (evOne z x)
  have add := top_translation (M := M) c.property.grade z (s.translate a₂ c z hz).property.grade
  rw [add,LinearMap.add_apply,map_add]

variable [CommRing C] [Algebra k C] [Algebra C R] [IsScalarTower k C R]
  [Module C (Top k h q)] [IsScalarTower k C (Top k h q)]
  [IsScalarTower C (Env k R) (Top k h q)]
  [IsNoetherianRing C] [Module.Finite C (Top k h q)]
  (I : Ideal C) [IsAdicComplete I C] [FiniteDimensional k (C ⧸ I)] (hI : I ≤ Ideal.jacobson ⊥)
  {L : Type*} {Ext : L → Type*}
  (cmp : (barDifferential M).SimpleComparison (-q) Ext)
  (bound : ∀ i, Subsingleton (Ext i))

set_option maxHeartbeats 500000 in
def realization : Realization (k := k) (I := ι)
    (u := fun i => (χ i).m) (v := fun i => (χ i).m) (q := fun i => (χ i).r)
    (fun i : ι => (χ i).block) (StrictLifts M.g h q M.u M.m n f u') where
  X i := cochains k (F i) M.g M.u (-q)
  Y i := cochains k (F i) M.g M.u (-q+1)
  diff i := (d M (actions k R (F i)) (-q)).toAddMonoidHom
  eval i := (χ i).eval
  ontoImage i := (χ i).ontoImage
  input := (barDifferential M).coordinateCover I hI cmp bound (s.labelledTop a₁ a₂ c χ)
    (s.labelledTop_onto a₁ a₂ c χ eig distinct)
  applyChange z hz := s.translate a₂ c z hz
  unary c' i := (χ i).transport (LinearMap.lcomp k (F i) (s.layerMap a₁ a₂ c'))
  unary_change z hz i j := by
    let e := s.projections a₁ a₂ c χ i j
    have he : d M (actions k R (F i)) (-q) (post M.g M.u (-q) (e.restrictScalars k) z) = 0 := by
      change (barDifferential M).d (F i) (-q) (post M.g M.u (-q) (e.restrictScalars k) z) = 0
      rw [← (barDifferential M).naturality (-q) e]
      exact (congrArg (post M.g M.u (-q+1) (e.restrictScalars k)) hz).trans (map_zero _)
    exact (χ i).change _ _ _ he (s.projection_change a₁ a₂ c e z hz he)

#print axioms labelledTop_onto
#print axioms projection_change
#print axioms realization
end StageData
end HigherReconstruction.HHPrimitive

