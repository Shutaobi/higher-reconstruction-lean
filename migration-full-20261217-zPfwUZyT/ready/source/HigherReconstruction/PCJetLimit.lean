import HigherReconstruction.PCCofinal
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# From all open quotients to prescribed surjective jet coordinates

A chart supplies quotient maps, not a completed tensor theorem. The
transition map on the tensor fibers is proved to be the actual tensor of
the transitions, by descent along the surjective algebraic projection.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
open HigherReconstruction.CompletedBarBirthLimit
open scoped TensorProduct
universe u
variable {R : Type u} [CommRing R]
variable {X Y : ℕ → Type u} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]

def sequenceEquiv (d : ∀ i, X (i+1) →ₗ[R] X i) (d' : ∀ i, Y (i+1) →ₗ[R] Y i)
    (e : ∀ i, X i ≃ₗ[R] Y i) (h : ∀ i x, e i (d i x) = d' i (e (i+1) x)) :
    sequences d ≃ₗ[R] sequences d' where
  toFun x := ⟨fun n => e n (x.val n),fun n =>
    (h n (x.val (n+1))).symm.trans (congrArg (e n) (x.property n))⟩
  invFun y := ⟨fun n => (e n).symm (y.val n),by
    intro n
    apply (e n).injective
    rw [h,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,y.property]⟩
  left_inv x := Subtype.ext (funext fun n => (e n).symm_apply_apply _)
  right_inv y := Subtype.ext (funext fun n => (e n).apply_symm_apply _)
  map_add' x y := Subtype.ext (funext fun n => map_add (e n) _ _)
  map_smul' a x := Subtype.ext (funext fun n => map_smul (e n) a _)

structure Chart (R P : Type u) [CommRing R] [AddCommGroup P] [Module R P]
    (X : ℕ → Type u) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)] where
  cut : ∀ n, P →ₗ[R] X n
  step : ∀ n, X (n+1) →ₗ[R] X n
  onto : ∀ n, Function.Surjective (cut n)
  natural : ∀ n p, step n (cut (n+1) p) = cut n p

namespace Chart
variable {P M : Type u} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
variable (C : Chart R P X) (D : Chart R M Y)

def basis : Basis R P where
  atLevel n := LinearMap.ker (C.cut n)
  anti := by
    apply antitone_nat_of_succ_le
    intro n p hp
    rw [LinearMap.mem_ker] at hp ⊢
    rw [← C.natural n p,hp,map_zero]

def chartEquiv (n : ℕ) : (P ⧸ C.basis.atLevel n) ≃ₗ[R] X n :=
  (C.cut n).quotKerEquivOfSurjective (C.onto n)

def fibers (n : ℕ) : Jet (diag C.basis D.basis n) ≃ₗ[R] X n ⊗[R] Y n :=
  TensorProduct.congr (C.chartEquiv n) (D.chartEquiv n)

theorem fibers_proj (n : ℕ) (z : P ⊗[R] M) :
    fibers C D n (proj (diag C.basis D.basis n) z) =
      TensorProduct.map (C.cut n) (D.cut n) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul _ _ => rfl
  | add _ _ hx hy => simp only [map_add,hx,hy]

def bond (n : ℕ) : X (n+1) ⊗[R] Y (n+1) →ₗ[R] X n ⊗[R] Y n :=
  TensorProduct.map (C.step n) (D.step n)

theorem fibers_natural (n : ℕ) (z : Jet (diag C.basis D.basis (n+1))) :
    fibers C D n (diagStep C.basis D.basis n z) = bond C D n (fibers C D (n+1) z) := by
  obtain ⟨x,rfl⟩ := proj_surj _ z
  rw [diagStep,down_proj,fibers_proj,fibers_proj]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p m => rw [bond,TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
      C.natural,D.natural]
  | add _ _ hx hy => simp only [map_add,hx,hy]

abbrev TensorLimit := sequences (k:=R) (Y:=fun i => X i ⊗[R] Y i) (bond C D)

def limitEquiv : Completed C.basis D.basis ≃ₗ[R] TensorLimit C D :=
  diagEquiv C.basis D.basis ≪≫ₗ
    sequenceEquiv (X:=fun i => Jet (diag C.basis D.basis i)) (Y:=fun i => X i ⊗[R] Y i)
      (diagStep C.basis D.basis) (bond C D) (fibers C D) (fibers_natural C D)

theorem limitEquiv_eval (n : ℕ) (x : Completed C.basis D.basis) :
    (limitEquiv C D x).val n = fibers C D n (x.val (diag C.basis D.basis n)) := rfl

theorem limitEquiv_canonical (n : ℕ) (z : P ⊗[R] M) :
    (limitEquiv C D (canonical C.basis D.basis z)).val n =
      TensorProduct.map (C.cut n) (D.cut n) z := fibers_proj C D n z

#print axioms chartEquiv
#print axioms fibers_natural
#print axioms limitEquiv
#print axioms limitEquiv_canonical
end Chart
end HigherReconstruction.PCTensor

