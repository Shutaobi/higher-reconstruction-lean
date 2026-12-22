import Mathlib.RingTheory.TensorProduct.Finite
import HigherReconstruction.HHBlockRange

/-!
# Uniform cardinality bound for distinct simple bimodules

Pick one nonzero vector per block. Simultaneous evaluation is onto by
Schur and block orthogonality. The preceding jet calculation lets us
restrict this onto map to a *fixed* finite-dimensional source.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Block
open Module MulOpposite
open scoped TensorProduct Pointwise

universe u
variable {k C R B : Type u} [Field k] [CommRing C] [Algebra k C]
  [Ring R] [Algebra k R] [Algebra C R] [IsScalarTower k C R]
  [Ring B] [Algebra k B]
  (I : Ideal C) (hI : I ≤ Ideal.jacobson ⊥) (eig : EigenInput k)


variable {ι : Type u} [Fintype ι] (F : ι → Type u)
    [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)]
    [∀ i, Module (Env k R) (F i)] [∀ i, IsScalarTower k (Env k R) (F i)]
    [∀ i, FiniteDimensional k (F i)] [∀ i, IsSimpleModule (Env k R) (F i)]
    (distinct : ∀ i j, i ≠ j → ¬ Nonempty (F i ≃ₗ[Env k R] F j))

def eval (w : ∀ i, F i) (i : ι) (_ : Unit) : Env k R →ₗ[Env k R] F i :=
  LinearMap.toSpanSingleton (Env k R) (F i) (w i)

include hI eig distinct in
theorem eval_onto (w : ∀ i, F i) (hw : ∀ i, w i ≠ 0)
    (s : Jet k R I 1 →ₗ[k] R) (hs : (reduce k R I 1).comp s = LinearMap.id) :
    Function.Surjective (((joint (eval (R:=R) (k:=k) F w)).restrictScalars k).comp
      (box I s)) := by
  have li : ∀ i, LinearIndependent k (eval (R:=R) (k:=k) F w i) := by
    intro i
    apply (linearIndependent_unique_iff _).mpr
    intro h
    apply hw i
    have e := LinearMap.congr_fun h 1
    change (1 : Env k R) • w i = 0 at e
    rwa [one_smul] at e
  intro y
  obtain ⟨x,rfl⟩ := joint_onto eig distinct (eval F w) li y
  obtain ⟨u,hu⟩ := covers I hI eig s hs x
  exact ⟨u,funext fun i => funext fun _ => hu (F i) (w i)⟩

def line (w : ∀ i, F i) : (ι → k) →ₗ[k] (∀ i, Unit → F i) where
  toFun c i _ := c i • w i
  map_add' c d := funext fun i => funext fun _ => add_smul (c i) (d i) (w i)
  map_smul' a c := funext fun i => funext fun _ => mul_smul a (c i) (w i)

include hI eig distinct in
theorem bound [IsNoetherianRing C] [Module.Finite C R] [FiniteDimensional k (C ⧸ I)] :
    Fintype.card ι ≤ finrank k (Box k R I) := by
  classical
  have ex (i : ι) : ∃ v : F i, v ≠ 0 := by
    letI := IsSimpleModule.nontrivial (Env k R) (F i)
    exact exists_ne 0
  choose w hw using ex
  have inj : Function.Injective (line (k:=k) F w) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    funext i
    exact (smul_eq_zero.mp (show c i • w i = 0 from congrFun (congrFun hc i) ())).resolve_right (hw i)
  have onto : Function.Surjective (reduce k R I 1) := (power k R I 1).mkQ_surjective
  obtain ⟨s,hs⟩ := (reduce k R I 1).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)
  have surj := eval_onto I hI eig F distinct w hw s hs
  letI := finite_jet (k:=k) k R I 1
  rw [← Module.finrank_pi k]
  let f := ((joint (eval (k:=k) (R:=R) F w)).restrictScalars k).comp (box I s)
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  have gj : Function.Injective g :=
    (show Function.LeftInverse f g from fun x => LinearMap.congr_fun hg x).injective
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans
    (LinearMap.finrank_le_finrank_of_injective gj)

end HigherReconstruction.HHPrimitive.Block
