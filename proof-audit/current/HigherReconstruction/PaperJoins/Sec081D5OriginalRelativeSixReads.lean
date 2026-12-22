import HigherReconstruction.GKExtended
import HigherReconstruction.D5GeoCechDualColumns

set_option autoImplicit false

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Moment Moment.Transfer
open scoped BigOperators
universe u

/-- The source is the full relative presentation, and the target action is on
the *given* section module U, not on the regular representation of Γ. B is
the Cartan coefficient ring, while R is the ring on this geometric open.
The six diagonal inclusion reads imply the six full projector identities;
no named κ, projector equality, surjectivity, or injectivity is an input. -/
theorem sixReadsOnOriginal22
    {B R Γ SigmaRing U : Type u} [CommRing B] [CommRing R]
    [Ring Γ] [Algebra B Γ] [Ring SigmaRing] [Algebra B SigmaRing]
    [AddCommGroup U] [Module R U]
    {b : Weyl.Vec B} (D : Extending.Extended b Γ) (initial : Extending.Universal D)
    (H : Extending.Extended b SigmaRing) (ev : SigmaRing →+* (Module.End R U)ᵐᵒᵖ)
    (C : Option _root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.V → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (inc : ∀ i, C i →ₗ[R] U) (pr : ∀ i, U →ₗ[R] C i)
    (cover : ∀ x : U, (∑ i, inc i (pr i x)) = x)
    (diag : ∀ i (y : C i), (ev (H.E i)).unop (inc i y) = inc i y) :
    ∃! κ : Γ →ₐ[B] SigmaRing,
      ((∀ i, κ (D.E i) = H.E i) ∧ (∀ a, κ (D.X a) = H.X a) ∧
        κ D.U = H.U ∧ κ D.Z = H.Z) ∧
      (∀ i, ev (κ (D.E i)) = MulOpposite.op ((inc i).comp (pr i))) := by
  classical
  obtain ⟨κ, hκ, uniq⟩ := initial H
  refine ⟨κ, ⟨hκ, ?_⟩, fun f hf => uniq f hf.1⟩
  have away (i l : Option _root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.V) (h : l ≠ i) (y : C l) :
      (ev (H.E i)).unop (inc l y) = 0 := by
    have prod : ev (H.E l) * ev (H.E i) = 0 := by
      rw [← ev.map_mul, H.ortho l i, if_neg h, map_zero]
    have a := congrArg (fun z : (Module.End R U)ᵐᵒᵖ => z.unop (inc l y)) prod
    change (ev (H.E i)).unop ((ev (H.E l)).unop (inc l y)) = 0 at a
    rw [diag l y] at a
    exact a
  intro i
  rw [hκ.1 i]
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro x
  change (ev (H.E i)).unop x = inc i (pr i x)
  calc
    _ = (ev (H.E i)).unop (∑ l, inc l (pr l x)) :=
      congrArg (fun y : U => (ev (H.E i)).unop y) (cover x).symm
    _ = ∑ l, (ev (H.E i)).unop (inc l (pr l x)) := map_sum _ _ _
    _ = (ev (H.E i)).unop (inc i (pr i x)) :=
      Finset.sum_eq_single i (fun l _ h => away i l h (pr l x))
        (fun h => (h (Finset.mem_univ i)).elim)
    _ = _ := diag i (pr i x)

#print axioms sixReadsOnOriginal22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
