import HigherReconstruction.DiagonalBRTVLiteralSignedShiftSameChosenQuotientInverse21
import HigherReconstruction.FDWeak

/-! From the ordinary defect on the exact chosen α, β and t', read
the same S' as a linear retract before taking any stable class.
The weak-list induction traces the two factors separately. -/
noncomputable section
universe u

namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth
variable {R M N X : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup X] [Module R X]

theorem weak_of_two_term_retraction21
    (a : M →ₗ[R] X) (b : X →ₗ[R] M) (p : N →ₗ[R] X) (t : X →ₗ[R] N)
    (h : ∀ x, a (b x) - p (t x) = x)
    (l : List R) (wM : Weak M l) (wN : Weak N l) : Weak X l := by
  induction l with
  | nil => trivial
  | cons r l ih =>
    rw [Weak] at wM wN ⊢
    refine ⟨ih wM.1 wN.1, ?_⟩
    intro x hx
    have hb := maps l b hx
    have ht := maps l t hx
    rw [map_smul] at hb ht
    have h₁ : a (b x) ∈ part l X := maps l a (wM.2 _ hb)
    have h₂ : p (t x) ∈ part l X := maps l p (wN.2 _ ht)
    exact (h x) ▸ (part l X).sub_mem h₁ h₂

#print axioms weak_of_two_term_retraction21
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSignedShift_otherQuotientSplit_read21
    (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (α : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] S'.M)
    (β : S'.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (t' : S'.M →ₗ[R] J'.M)
    (h : α.comp β - LinearMap.id = top.p.comp t') (x : S'.M) :
    α (β x) - top.p (t' x) = x := by
  have e : α (β x) - x = top.p (t' x) := LinearMap.congr_fun h x
  calc
    _ = α (β x) - (α (β x) - x) := congrArg (fun y : S'.M => α (β x) - y) e.symm
    _ = _ := sub_sub_cancel _ _

theorem literalSignedShift_otherQuotientRetract_ofDefect21
    (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (α : (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M →ₗ[R] S'.M)
    (β : S'.M →ₗ[R] (s.entryCok (Factor.literalSuspendFactor31 Q.down)).M)
    (t' : S'.M →ₗ[R] J'.M)
    (h : α.comp β - LinearMap.id = top.p.comp t') :
    (α.coprod top.p).comp (β.prod (-t')) = LinearMap.id := by
  refine LinearMap.ext ?_
  intro x
  change α (β x) + top.p (-(t' x)) = x
  rw [map_neg, ← sub_eq_add_neg]
  exact literalSignedShift_otherQuotientSplit_read21 s Q J' S' top α β t' h x

#print axioms literalSignedShift_otherQuotientSplit_read21
#print axioms literalSignedShift_otherQuotientRetract_ofDefect21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
