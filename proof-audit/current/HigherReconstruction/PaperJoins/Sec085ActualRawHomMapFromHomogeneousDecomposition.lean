import HigherReconstruction.DiagonalPeriodTable
import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31

/- Extend a genuine strict dg functor on graded Hom complexes to the raw
total Hom modules of an old enhancement. The direct sum below is forced
by the actual Chains.internal field, not requested again from the caller.
Products and differentials will be checked on these same summands. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HigherReconstruction.PointRecovery.Morita
universe u v w
set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 600000

def actualFoldHomogeneousChainMaps85 {k : Type u} [Field k]
    {A : Type v} {B : Type w} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (p : ℤ → Submodule k A)
    (split : DirectSum.IsInternal p) (t : ∀ n, p n →ₗ[k] B) : A →ₗ[k] B :=
  (DirectSum.toModule k ℤ B t).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap p) split).symm.toLinearMap

theorem actualFoldHomogeneousChainMapsOnSummand85 {k : Type u} [Field k]
    {A : Type v} {B : Type w} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (p : ℤ → Submodule k A)
    (split : DirectSum.IsInternal p) (t : ∀ n, p n →ₗ[k] B) (i : ℤ) (x : p i) :
    actualFoldHomogeneousChainMaps85 p split t x.val = t i x := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap p) split
  have h : e.symm x.val = DirectSum.lof k ℤ (fun j => p j) i x := by
    apply e.injective
    rw [e.apply_symm_apply]
    change x.val = DirectSum.coeLinearMap p (DirectSum.lof k ℤ (fun j => p j) i x)
    rw [DirectSum.lof_eq_of,DirectSum.coeLinearMap_of]
  change DirectSum.toModule k ℤ B t (e.symm x.val) = _
  rw [h, DirectSum.toModule_lof]

@[elab_as_elim] theorem actualChainsFiniteHomogeneousInduction85
    {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
    (p : ℤ → Submodule k A) (hp : DirectSum.IsInternal p) (Q : A → Prop)
    (z : Q 0) (g : ∀ i (x : p i), Q x.val)
    (a : ∀ x y, Q x → Q y → Q (x+y)) (x : A) : Q x := by
  obtain ⟨s,hs⟩ := hp.2 x
  change DirectSum.coeLinearMap p s = x at hs
  rw [← hs]
  clear hs
  induction s using DirectSum.induction_on with
  | zero => simpa only [map_zero] using z
  | of i y => simpa only [DirectSum.coeLinearMap_of] using g i y
  | add t r ht hr => simpa only [map_add] using a _ _ ht hr

variable {k : Type u} [Field k] {O : Type v} {U : Type w}
  {A : Chains k O} {D : Chains k U} {f : O → U}

def actualStrictTableTotalHomMap85 (g : A.table.StrictConeFunctor31 D.table f)
    (X Y : O) : A.raw.Hom X Y →ₗ[k] D.raw.Hom (f X) (f Y) :=
  actualFoldHomogeneousChainMaps85 (A.raw.space k X Y) (A.internal X Y)
    (fun n => (D.raw.space k (f X) (f Y) n).subtype.comp ((g.map X Y).app n))

theorem actualStrictTableTotalHomMapOnSummand85 (g : A.table.StrictConeFunctor31 D.table f)
    (X Y : O) (n : ℤ) (a : A.raw.space k X Y n) :
    actualStrictTableTotalHomMap85 g X Y a.val = ((g.map X Y).app n a).val :=
  actualFoldHomogeneousChainMapsOnSummand85 (A.raw.space k X Y) (A.internal X Y)
    (fun i => (D.raw.space k (f X) (f Y) i).subtype.comp ((g.map X Y).app i)) n a

#print axioms actualFoldHomogeneousChainMapsOnSummand85
#print axioms actualChainsFiniteHomogeneousInduction85
#print axioms actualStrictTableTotalHomMapOnSummand85
end HigherReconstruction.Periodic.Cat
end