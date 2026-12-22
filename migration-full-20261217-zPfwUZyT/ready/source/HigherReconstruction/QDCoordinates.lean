import HigherReconstruction.QDMask

/-!
# Identification with *all* coefficients on surviving paths

This is a product of copies of k, not the finite-support path algebra.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Path
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (finish finish_append composable_append)
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first sumCuts_only_last wordDegree degree_append)
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]
  {A : Discrete k V} {D : Pointed A}
  {I J : Type u} (q : GradedQuiver I J) (e : I)

namespace Model
variable {q e} (M : Model q e D)

open HigherReconstruction.PCTensor

def select : Dual k V →ₗ[k] (q.Miss e → k) :=
  LinearMap.pi (fun i => Module.Dual.eval k V (M.b i.val))

theorem select_apply (f : Dual k V) (p : q.Miss e) :
    M.select f p = f (M.b p.val) := rfl

def extend : (q.Miss e → k) →ₗ[k] Dual k V where
  toFun f := M.b.constr k (fun p => if h : q.Visits e p then 0 else f ⟨p,h⟩)
  map_add' := by
    intro f g
    apply M.b.ext; intro p
    rw [LinearMap.add_apply,M.b.constr_basis,M.b.constr_basis,M.b.constr_basis]
    split <;> simp
  map_smul' := by
    intro c f
    apply M.b.ext; intro p
    rw [LinearMap.smul_apply,M.b.constr_basis,M.b.constr_basis]
    split <;> simp

theorem extend_apply (f : q.Miss e → k) (p : q.Path) :
    M.extend f (M.b p) = if h : q.Visits e p then 0 else f ⟨p,h⟩ := by
  change M.b.constr k (fun p => if h : q.Visits e p then 0 else f ⟨p,h⟩) (M.b p) = _
  rw [M.b.constr_basis]

theorem select_extend (f : q.Miss e → k) : M.select (M.extend f) = f := by
  funext p
  rw [M.select_apply,M.extend_apply,dif_neg p.property]

theorem mask_path (p : q.Path) : M.mask (M.b p) = if q.Visits e p then 0 else M.b p := by
  have h := M.mask_t p.start p.arrows
  rw [M.valid _ _ p.valid] at h
  by_cases he : q.Visits e p
  · rw [if_pos he];exact h.trans (if_pos (show Hit q e _ _ from he))
  · rw [if_neg he];exact h.trans (if_neg (show ¬Hit q e _ _ from he))

theorem extend_select (f : Dual k V) : M.extend (M.select f) = f.comp M.mask := by
  apply M.b.ext;intro p
  rw [LinearMap.comp_apply,M.extend_apply,M.mask_path]
  by_cases h : q.Visits e p
  · rw [dif_pos h,if_pos h,map_zero]
  · rw [dif_neg h,if_neg h,M.select_apply]

def coord : Dual k D.cuts.ground →ₗ[k] (q.Miss e → k) :=
  M.select.comp (transpose M.keep)

theorem coord_cut (f : Dual k V) : M.coord (D.cuts.cut f) = M.select f := by
  funext p
  change f (M.mask (M.b p.val)) = f (M.b p.val)
  rw [M.mask_path,if_neg p.property]

theorem coord_inv (f : Dual k D.cuts.ground) : D.cuts.cut (M.extend (M.coord f)) = f := by
  change D.cuts.cut (M.extend (M.select (transpose M.keep f))) = f
  rw [M.extend_select]
  apply LinearMap.ext; intro x
  change f (M.keep (M.mask x.val)) = f x
  rw [M.mask_fix _ x.property,M.keep_fix]

theorem coord_inj : Function.Injective M.coord := by
  intro f g h
  exact (M.coord_inv f).symm.trans ((congrArg (fun x => D.cuts.cut (M.extend x)) h).trans
    (M.coord_inv g))

theorem coord_onto : Function.Surjective M.coord := by
  intro f
  exact ⟨D.cuts.cut (M.extend f),(M.coord_cut _).trans (M.select_extend _)⟩

def coefficients : Dual k D.cuts.ground ≃ₗ[k] (q.Miss e → k) :=
  LinearEquiv.ofBijective M.coord ⟨M.coord_inj,M.coord_onto⟩

#print axioms extend_select
#print axioms coefficients
end Model
end HigherReconstruction.PCDual.Path
