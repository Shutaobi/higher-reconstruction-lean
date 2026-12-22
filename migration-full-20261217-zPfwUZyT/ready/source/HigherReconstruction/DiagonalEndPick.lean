import HigherReconstruction.DiagonalEndCochain

/-!
# Integer weight projections on Laurent-linear End(Δ)

These project to a single degree without assuming a splitting of complexes.
-/
namespace HigherReconstruction.DiagonalWeights
noncomputable section
open FormalDiagonalHessian
open scoped Classical
variable {A B M : Type*} [CommRing A] [AddCommGroup M] [Module (Periodic A) M]
    [Fintype B] (b : Module.Basis B (Periodic A) M) (w : B → ℤ)

def pickCoeff (m : ℤ) (x : Periodic A) : Periodic A :=
  if 2*(m/2)=m then AddMonoidAlgebra.single (m/2) (x (m/2)) else 0

theorem pickCoeff_mono (m : ℤ) (x : Periodic A) : Mono m (pickCoeff m x) := by
  unfold pickCoeff
  split
  · next h => exact Mono.single _ _ h
  · exact Mono.zero _

theorem pickCoeff_on {d : ℤ} {x : Periodic A} (h : Mono d x) (m : ℤ) :
    pickCoeff m x = if d=m then x else 0 := by
  by_cases e : d=m
  · subst d
    rw [if_pos rfl,pickCoeff]
    split
    · exact h.pack.symm
    · next hg => exact (h.odd_zero hg).symm
  · rw [if_neg e,pickCoeff]
    split
    · next hm => rw [h _ (by omega),AddMonoidAlgebra.single_zero]
    · rfl

def pickOp (n : ℤ) (t : Module.End (Periodic A) M) : Module.End (Periodic A) M :=
  (LinearMap.toMatrix b b).symm
    (Matrix.of fun i j => pickCoeff (n+w i-w j) (b.repr (t (b j)) i))

theorem pickOp_apply (n : ℤ) (t : Module.End (Periodic A) M) (i j : B) :
    b.repr (pickOp b w n t (b j)) i = pickCoeff (n+w i-w j) (b.repr (t (b j)) i) := by
  rw [← LinearMap.toMatrix_apply,pickOp,LinearEquiv.apply_symm_apply,Matrix.of_apply]

theorem pickOp_degree (n : ℤ) (t : Module.End (Periodic A) M) :
    degree b w n (pickOp b w n t) := by
  intro i j
  rw [pickOp_apply]
  exact pickCoeff_mono _ _

theorem pickOp_on {d : ℤ} {t : Module.End (Periodic A) M} (ht : degree b w d t) (n : ℤ) :
    pickOp b w n t = if d=n then t else 0 := by
  apply b.ext
  intro j
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  rw [pickOp_apply,pickCoeff_on (ht i j)]
  split
  · next h => rw [if_pos (by omega)]
  · next h => rw [if_neg (by omega),LinearMap.zero_apply,map_zero,Finsupp.zero_apply]

theorem pickOp_add (n : ℤ) (x y : Module.End (Periodic A) M) :
    pickOp b w n (x+y) = pickOp b w n x + pickOp b w n y := by
  apply b.ext
  intro j
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  rw [pickOp_apply,LinearMap.add_apply,map_add,Finsupp.add_apply,LinearMap.add_apply,
    map_add,Finsupp.add_apply,pickOp_apply,pickOp_apply]
  unfold pickCoeff
  split
  · rw [← AddMonoidAlgebra.single_add]; rfl
  · rw [zero_add]

#print axioms pickOp_on
#print axioms pickOp_add
end
end HigherReconstruction.DiagonalWeights
