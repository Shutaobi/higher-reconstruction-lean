import HigherReconstruction.PeifferPSDerivative
import HigherReconstruction.PeifferCorner
import HigherReconstruction.FEResult

/-! # Derivatives of the equation kill the actual finite quotient

The entrywise derivative of a map between free modules is its commutator
with the coordinatewise connection. Differentiate A B = w·id; B A = w·id
is what puts the second factor on the quotient module. No Jacobian or
annihilator theorem is imported. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open SeriesRing
universe u
variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ}
namespace Pair
variable (D : Diff S)

def grad (n : ℕ) : (Fin n → S) →+ (Fin n → S) where
  toFun x i := D.toAddMonoidHom (x i)
  map_add' x y := funext fun i => map_add D.toAddMonoidHom (x i) (y i)
  map_zero' := funext fun _ => map_zero D.toAddMonoidHom

theorem grad_smul (a : S) (x : Fin n → S) :
    grad D n (a • x) = D.toAddMonoidHom a • x + a • grad D n x :=
  funext fun i => D.prod a (x i)

def entry (A : (Fin m → S) →ₗ[S] (Fin n → S)) :
    (Fin m → S) →ₗ[S] (Fin n → S) where
  toFun x := grad D n (A x) - A (grad D m x)
  map_add' x y := by simp only [map_add]; abel
  map_smul' a x := by
    rw [map_smul,grad_smul,grad_smul,map_add,map_smul,map_smul,RingHom.id_apply,smul_sub]
    abel

variable {h : Hyp S R} (d : Pair h m n)
theorem product_derivative (x : Fin n → S) :
    entry D d.A (d.B x) + d.A (entry D d.B x) = D.toAddMonoidHom h.w • x := by
  change (grad D _ (d.A (d.B x)) - _) + d.A (_ - d.B _) = _
  rw [map_sub,d.AB,d.AB,grad_smul]
  abel

variable {e : Slice S (Fin m → S) (Fin n → S) M}
theorem descends (first : d.A = e.i) :
    ∃ j : M →ₗ[R] (Fin m → R), ∀ x, j (e.p x) = h.reduced m (d.B x) := by
  obtain ⟨u,hu⟩ := e.descend ((h.reduced m).comp d.B) (fun x => by
    rw [LinearMap.comp_apply,←first,d.BA,map_smul,h.annihilate])
  obtain ⟨j,hj⟩ := h.change u
  exact ⟨j,fun x => (hj _).trans (hu x)⟩

theorem free_factorization (first : d.A = e.i) :
    ∃ (j : M →ₗ[R] (Fin m → R)) (f : (Fin m → R) →ₗ[R] M),
      (∀ x, j (e.p x) = h.reduced m (d.B x)) ∧
      (∀ x, f (h.reduced m x) = e.p (entry D d.A x)) ∧
      ∀ z, f (j z) = algebraMap S R (D.toAddMonoidHom h.w) • z := by
  obtain ⟨j,hj⟩ := d.descends first
  obtain ⟨f,hf⟩ := h.down (e.p.comp (entry D d.A))
  refine ⟨j,f,hj,hf,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := e.onto z
  rw [hj,hf,LinearMap.comp_apply,IsScalarTower.algebraMap_smul,← map_smul,
    ← d.product_derivative D x,map_add,first,e.zero,add_zero]

theorem factors (first : d.A = e.i) :
    Factors R M (algebraMap S R (D.toAddMonoidHom h.w)) := by
  classical
  obtain ⟨j,f,_,_,a⟩ := d.free_factorization D first
  let b := Module.Free.chooseBasis R (Fin m → R)
  refine ⟨Module.Free.ChooseBasisIndex R (Fin m → R),inferInstance,
    fun i => (b.coord i).comp j,fun i => f (b i),?_⟩
  intro z
  have t := congrArg f (b.sum_repr (j z))
  rw [map_sum] at t
  simp only [map_smul] at t
  exact t.trans (a z)

#print axioms product_derivative
#print axioms free_factorization
#print axioms factors
end Pair
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

