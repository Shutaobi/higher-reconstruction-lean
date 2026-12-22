import HigherReconstruction.HHPrimitiveMultiplicity
import HigherReconstruction.HHPrimitiveProjection

/-!
# §4 critical correction: the actual surjection modulo unary images

This is the original exact-sequence route. Only the full model E₂
is required to have vanishing in degree d+1. The hypothesis on the
inverse uses the *lower* arrays, and the conclusion is the precise
hypothesis previously needed by StageData.correct_surjective.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}

variable {C : Type u} {E : Model k C R}

theorem Window.vanishes (w : Window E N q) (v : Vanishes E D (-q)) : Vanishes N D (-q) := by
  rw [vanishes_iff] at v ⊢
  exact ⟨fun x y => w.injective D (p := -q) le_rfl (v.elim _ _)⟩

namespace StageData
variable {f : Arrays k A B} (s : StageData M N.g q N.m f N.u)
  (id0 : M.UnaryOnH0 N f) (F : StrictLifts M.g N.g q M.u M.m N.m f N.u)
variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k N.g q)] [IsScalarTower k (Env k R) (Top k N.g q)]
  [Module (Env k R) X] [IsScalarTower k (Env k R) X]
  (a₁ : SourceActions M q) (a₂ : PulledActions (h := N.g) (q := q) M N.m f)
  (aN : SourceActions N q)

include id0 aN in
theorem modulo_one (g : LowerArrow N M q) (inv : (s.arrow id0).Retracts g)
    (inv' : g.Retracts (s.arrow id0)) (w : Window E N q)
    (van : Vanishes E (actions k R X) (-q)) (y : Top k M.g q →ₗ[Env k R] X) :
    ∃ x : Top k N.g q →ₗ[Env k R] X, y - x.comp (s.layerMap a₁ a₂ F) ∈
      LinearMap.range (evalCycles (X := X) a₁ s.minimal s.deep) := by
  let e := (s.arrow id0).equiv g s.minimal s.unit'.unary_zero s.deep
    (actions k R X) inv inv' (-q)
  obtain ⟨b,hb⟩ := e.surjective (connect a₁ s.minimal s.deep y)
  obtain ⟨x,rfl⟩ := connect_surjective aN s.unit'.unary_zero s.deep (w.vanishes van) b
  refine ⟨x,?_⟩
  rw [eval_connect_exact,LinearMap.mem_ker,map_sub,sub_eq_zero,s.natural id0 F a₁ a₂ aN]
  exact hb.symm

include id0 aN in
theorem modulo_all (g : LowerArrow N M q) (inv : (s.arrow id0).Retracts g)
    (inv' : g.Retracts (s.arrow id0)) (w : Window E N q)
    {ι : Type u} (V : ι → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module (Env k R) (V i)]
    [∀ i, IsScalarTower k (Env k R) (V i)]
    [∀ i, FiniteDimensional k (V i)]
    {L : Type*} {Ext : L → Type*}
    (cmp : (barDifferential E).SimpleComparison (-q) Ext)
    (bound : ∀ i, Subsingleton (Ext i)) :
    s.OntoModulo a₁ a₂ F V := by
  intro i
  exact s.modulo_one id0 F a₁ a₂ aN g inv inv' w
    ((barDifferential E).finite_exact cmp bound (V i))

include s id0 a₁ aN in
theorem full_matrix_iff (g : LowerArrow N M q) (inv : (s.arrow id0).Retracts g)
    (inv' : g.Retracts (s.arrow id0)) (w : Window E N q)
    (hp : p+1 = -q) [FiniteDimensional k X]
    (fm : letI := leftModule k R (Top k M.g q); Module.Finite R (Top k M.g q))
    (fn : letI := leftModule k R (Top k N.g q); Module.Finite R (Top k N.g q))
    [FiniteDimensional k ((linearBar M (actions k R X)).H p)]
    [FiniteDimensional k ((linearBar E (actions k R X)).H p)]
    (vm : Vanishes M (actions k R X) (-q)) (ve : Vanishes E (actions k R X) (-q)) :
    Module.finrank k (Top k N.g q →ₗ[Env k R] X) = Module.finrank k (Top k M.g q →ₗ[Env k R] X) ↔
    Module.finrank k ((linearBar E (actions k R X)).H p) =
      Module.finrank k ((linearBar M (actions k R X)).H p) := by
  let e := w.comparison (actions k R X) hp.le
  letI := Module.Finite.of_injective e.toLinearMap e.injective
  rw [← e.finrank_eq]
  exact matrix_iff a₁ s.minimal s.deep aN s.unit'.unary_zero (s.arrow id0) g inv inv'
    hp fm fn vm (w.vanishes ve)

#print axioms Window.vanishes
#print axioms modulo_one
#print axioms modulo_all
#print axioms full_matrix_iff
end StageData
end HigherReconstruction.HHPrimitive

