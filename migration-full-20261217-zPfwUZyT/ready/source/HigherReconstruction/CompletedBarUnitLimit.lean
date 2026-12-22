import HigherReconstruction.CompletedBarUnitInsertion
import Mathlib.Topology.Constructions

/-!
# Naturality and inverse limits of the actual unit insertion

The maps below come from algebra homomorphisms preserving 1, plus
the corresponding linear module map. In the inverse limit the
operators are induced by the actual finite tensor operators, not
chosen from an assumed contracting homotopy.
-/

noncomputable section

namespace HigherReconstruction.CompletedBarUnitLimit

open HigherReconstruction.CompletedBarUnitInsertion
open LinearMap
open scoped TensorProduct

universe u

section Natural

variable (k R R' N N' : Type u) [CommRing k] [CommRing R] [CommRing R']
  [Algebra k R] [Algebra k R'] [AddCommGroup N] [AddCommGroup N']
  [Module k N] [Module k N'] [Module R N] [Module R' N']
  [IsScalarTower k R N] [IsScalarTower k R' N']

/-- A k-algebra map together with a k-linear map that respects the
original right module actions (R and R' are commutative). -/
structure Arrow where
  alg : R →ₐ[k] R'
  mod : N →ₗ[k] N'
  action : ∀ r x, mod (r • x) = alg r • mod x

variable {k R R' N N'} (f : Arrow k R R' N N')

def mapTerm : (n : ℕ) → Term k R N n →ₗ[k] Term k R' N' n
  | 0 => f.mod
  | n+1 => TensorProduct.map (mapTerm n) f.alg.toLinearMap

omit [IsScalarTower k R N] [IsScalarTower k R' N'] in
@[simp] theorem mapTerm_zero (x : N) : mapTerm f 0 x = f.mod x := rfl

omit [IsScalarTower k R N] [IsScalarTower k R' N'] in
@[simp] theorem mapTerm_tmul (n : ℕ) (x : Term k R N n) (r : R) :
    mapTerm f (n+1) (x ⊗ₜ[k] r) = mapTerm f n x ⊗ₜ[k] f.alg r := rfl

theorem last_natural (n : ℕ) (x : Term k R N (n+1)) :
    mapTerm f n (last k R N n x) = last k R' N' n (mapTerm f (n+1) x) := by
  cases n with
  | zero =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x r => exact f.action r x
    | add x y hx hy => simp only [map_add,hx,hy]
  | succ n =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x r =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul,map_zero]
      | add x y hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
      | tmul a s =>
        change (mapTerm f n a) ⊗ₜ[k] f.alg (s*r) =
          (mapTerm f n a) ⊗ₜ[k] (f.alg s*f.alg r)
        rw [map_mul]

theorem rightAct_natural (n : ℕ) (x : Term k R N n) (r : R) :
    mapTerm f n (rightAct k R N n x r) = rightAct k R' N' n (mapTerm f n x) (f.alg r) :=
  last_natural f n (x ⊗ₜ[k] r)

theorem D_natural (n : ℕ) (x : Term k R N (n+1)) :
    mapTerm f n (D k R N n x) = D k R' N' n (mapTerm f (n+1) x) := by
  induction n with
  | zero => exact last_natural f 0 x
  | succ n ih =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x r =>
      rw [D_succ k R N n x r,mapTerm_tmul,D_succ k R' N' n (mapTerm f (n+1) x) (f.alg r)]
      rw [map_add,mapTerm_tmul,ih,map_smul,rightAct_natural]

omit [IsScalarTower k R N] [IsScalarTower k R' N'] in
theorem S_natural (n : ℕ) (x : Term k R N n) :
    mapTerm f (n+1) (S k R N n x) = S k R' N' n (mapTerm f n x) := by
  simp only [S,LinearMap.smul_apply,map_smul,insertUnit_apply,mapTerm_tmul,map_one]

end Natural


section Tower

variable (k : Type u) [CommRing k]

/-- One quotient algebra and its right module. -/
structure Stage where
  ring : Type u
  [comm : CommRing ring]
  [alg : Algebra k ring]
  carrier : Type u
  [add : AddCommGroup carrier]
  [modK : Module k carrier]
  [modR : Module ring carrier]
  [tower : IsScalarTower k ring carrier]

attribute [instance] Stage.comm Stage.alg Stage.add Stage.modK Stage.modR Stage.tower

/-- An inverse sequence, for example the simultaneously truncated
quotient module and quotient algebra at an adic level. Longer
transitions are compositions of the adjacent maps. -/
structure Tower where
  stage : ℕ → Stage k
  down : ∀ i, Arrow k (stage (i+1)).ring (stage i).ring
    (stage (i+1)).carrier (stage i).carrier

namespace Tower

variable {k} (A : Tower k)

abbrev level (i n : ℕ) := Term k (A.stage i).ring (A.stage i).carrier n

def coherent (n : ℕ) : Submodule k ((i : ℕ) → A.level i n) where
  carrier := {x | ∀ i, mapTerm (A.down i) n (x (i+1)) = x i}
  zero_mem' := by intro i; exact map_zero _
  add_mem' := by
    intro x y hx hy i
    change mapTerm (A.down i) n (x (i+1) + y (i+1)) = x i + y i
    rw [map_add,hx i,hy i]
  smul_mem' := by
    intro c x hx i
    change mapTerm (A.down i) n (c • x (i+1)) = c • x i
    rw [map_smul,hx i]

/-- The completed tensor degrees, in compatible quotient coordinates. -/
abbrev Limit (n : ℕ) := A.coherent n

def eval (n i : ℕ) : A.Limit n →ₗ[k] A.level i n :=
  (LinearMap.proj i).comp (A.coherent n).subtype

def induced {m n : ℕ} (u : ∀ i, A.level i m →ₗ[k] A.level i n)
    (comm : ∀ i x, mapTerm (A.down i) n (u (i+1) x) = u i (mapTerm (A.down i) m x)) :
    A.Limit m →ₗ[k] A.Limit n where
  toFun x := ⟨fun i => u i (x.val i), by
    intro i
    rw [comm,x.property i]⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (u i) (x.val i) (y.val i))
  map_smul' c x := Subtype.ext (funext fun i => map_smul (u i) c (x.val i))

@[simp] theorem eval_induced {m n i : ℕ} (u : ∀ i, A.level i m →ₗ[k] A.level i n)
    (h : ∀ i x, mapTerm (A.down i) n (u (i+1) x) = u i (mapTerm (A.down i) m x))
    (x : A.Limit m) :
    A.eval n i (A.induced u h x) = u i (A.eval m i x) := rfl

/-- Continuity in the explicit basis of projection kernels: agreeing
in any quotient level implies agreement at the same level after
applying the operator. No choice of coherent preimages is made. -/
theorem induced_same_level {m n i : ℕ} (u : ∀ i, A.level i m →ₗ[k] A.level i n)
    (h : ∀ i x, mapTerm (A.down i) n (u (i+1) x) = u i (mapTerm (A.down i) m x))
    {x y : A.Limit m} (has : A.eval m i x = A.eval m i y) :
    A.eval n i (A.induced u h x) = A.eval n i (A.induced u h y) := by
  rw [eval_induced,eval_induced,has]

def dLimit (n : ℕ) : A.Limit (n+1) →ₗ[k] A.Limit n :=
  A.induced (fun i => D k (A.stage i).ring (A.stage i).carrier n)
    (fun i x => D_natural (A.down i) n x)

def sLimit (n : ℕ) : A.Limit n →ₗ[k] A.Limit (n+1) :=
  A.induced (fun i => S k (A.stage i).ring (A.stage i).carrier n)
    (fun i x => S_natural (A.down i) n x)

theorem dLimit_continuous {n i : ℕ} {x y : A.Limit (n+1)}
    (h : A.eval (n+1) i x = A.eval (n+1) i y) :
    A.eval n i (A.dLimit n x) = A.eval n i (A.dLimit n y) :=
  A.induced_same_level _ _ h

theorem sLimit_continuous {n i : ℕ} {x y : A.Limit n}
    (h : A.eval n i x = A.eval n i y) :
    A.eval (n+1) i (A.sLimit n x) = A.eval (n+1) i (A.sLimit n y) :=
  A.induced_same_level _ _ h

theorem dLimit_sq (n : ℕ) (x : A.Limit (n+2)) :
    A.dLimit n (A.dLimit (n+1) x) = 0 := by
  apply Subtype.ext
  funext i
  exact D_sq k (A.stage i).ring (A.stage i).carrier n (x.val i)

theorem limit_augmentation_section (x : A.Limit 0) :
    A.dLimit 0 (A.sLimit 0 x) = x := by
  apply Subtype.ext
  funext i
  exact augmentation_section k (A.stage i).ring (A.stage i).carrier (x.val i)

/-- The actual degreewise inverse limit contracts; no general
right-exactness of inverse limits has been assumed. -/
theorem limit_contraction (n : ℕ) (x : A.Limit (n+1)) :
    A.dLimit (n+1) (A.sLimit (n+1) x) + A.sLimit n (A.dLimit n x) = x := by
  apply Subtype.ext
  funext i
  exact contraction k (A.stage i).ring (A.stage i).carrier n (x.val i)

theorem limit_augmentation_onto : Function.Surjective (A.dLimit 0) :=
  fun x => ⟨A.sLimit 0 x,A.limit_augmentation_section x⟩

theorem limit_exact_pair (n : ℕ) : Function.Exact (A.dLimit (n+1)) (A.dLimit n) := by
  intro x
  constructor
  · intro hx
    refine ⟨A.sLimit (n+1) x,?_⟩
    simpa [hx] using A.limit_contraction n x
  · rintro ⟨x,rfl⟩
    exact A.dLimit_sq n x

namespace Topological

local instance levelTop (i n : ℕ) : TopologicalSpace (A.level i n) := ⊥
local instance levelDiscrete (i n : ℕ) : DiscreteTopology (A.level i n) :=
  discreteTopology_bot _

local instance limitTop (n : ℕ) : TopologicalSpace (A.Limit n) :=
  TopologicalSpace.induced (fun x : A.Limit n => x.val) inferInstance

/-- Continuity in the induced product topology with discrete quotient
levels (the topology corresponding to the level-equality tests). -/
theorem induced_continuous {m n : ℕ} (u : ∀ i, A.level i m →ₗ[k] A.level i n)
    (h : ∀ i x, mapTerm (A.down i) n (u (i+1) x) = u i (mapTerm (A.down i) m x)) :
    Continuous (A.induced u h : A.Limit m → A.Limit n) := by
  have hc : Continuous (fun x : A.Limit m => fun i => u i (x.val i)) :=
    continuous_pi fun i => continuous_of_discreteTopology.comp
      ((continuous_apply i).comp continuous_subtype_val)
  exact hc.subtype_mk _

theorem d_continuous (n : ℕ) : Continuous (A.dLimit n : A.Limit (n+1) → A.Limit n) :=
  induced_continuous A _ _

theorem s_continuous (n : ℕ) : Continuous (A.sLimit n : A.Limit n → A.Limit (n+1)) :=
  induced_continuous A _ _

end Topological

/-- Compatible algebra and module quotient maps from the ordinary
object. Coherence on tensor degrees is a theorem, not a field. -/
structure From (B : Stage k) where
  leg : ∀ i, Arrow k B.ring (A.stage i).ring B.carrier (A.stage i).carrier
  ring : ∀ i r, (A.down i).alg ((leg (i+1)).alg r) = (leg i).alg r
  module : ∀ i x, (A.down i).mod ((leg (i+1)).mod x) = (leg i).mod x

variable {A} {B : Stage k} (g : A.From B)

theorem from_coherent (n i : ℕ) (x : Term k B.ring B.carrier n) :
    mapTerm (A.down i) n (mapTerm (g.leg (i+1)) n x) = mapTerm (g.leg i) n x := by
  induction n with
  | zero => exact g.module i x
  | succ n ih =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul z r => rw [mapTerm_tmul,mapTerm_tmul,mapTerm_tmul,ih,g.ring i r]
    | add z w hz hw => simp only [map_add,hz,hw]

/-- The actual ordinary-to-completed tensor map defined by reducing
each coefficient in every tensor slot. -/
def comparison (n : ℕ) : Term k B.ring B.carrier n →ₗ[k] A.Limit n where
  toFun x := ⟨fun i => mapTerm (g.leg i) n x,fun i => from_coherent g n i x⟩
  map_add' x y := Subtype.ext (funext fun i => map_add (mapTerm (g.leg i) n) x y)
  map_smul' c x := Subtype.ext (funext fun i => map_smul (mapTerm (g.leg i) n) c x)

theorem comparison_D (n : ℕ) (x : Term k B.ring B.carrier (n+1)) :
    comparison g n (D k B.ring B.carrier n x) = A.dLimit n (comparison g (n+1) x) := by
  apply Subtype.ext
  funext i
  exact D_natural (g.leg i) n x

theorem comparison_S (n : ℕ) (x : Term k B.ring B.carrier n) :
    comparison g (n+1) (S k B.ring B.carrier n x) = A.sLimit n (comparison g n x) := by
  apply Subtype.ext
  funext i
  exact S_natural (g.leg i) n x

theorem comparison_augmentation (x : B.carrier) (i : ℕ) :
    (comparison g 0 x).val i = (g.leg i).mod x := rfl


end Tower
end Tower

#print axioms last_natural
#print axioms D_natural
#print axioms S_natural
#print axioms Tower.dLimit_sq
#print axioms Tower.limit_augmentation_section
#print axioms Tower.limit_contraction
#print axioms Tower.limit_exact_pair
#print axioms Tower.Topological.d_continuous
#print axioms Tower.Topological.s_continuous
#print axioms Tower.comparison_D
#print axioms Tower.comparison_S
#print axioms Tower.comparison_augmentation

end HigherReconstruction.CompletedBarUnitLimit
