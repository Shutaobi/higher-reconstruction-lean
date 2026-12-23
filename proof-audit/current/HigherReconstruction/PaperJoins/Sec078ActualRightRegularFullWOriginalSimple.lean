import HigherReconstruction.PeifferFull
import Mathlib.Algebra.Algebra.Opposite

/-! Right regular normalization on the actual (uncompleted) adjoined dg algebra.
This is not an identification with the end-algebra of an arbitrary Perfect model. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap.DGSide BarCoderivation
universe u v
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)

/-- On the right regular module use left multiplication, not right multiplication. -/
abbrev originalRightRegular78 :
    (full W).T ≃ₐ[k] Module.End ((full W).T)ᵐᵒᵖ (full W).T :=
  AlgEquiv.moduleEndSelfOp (R := k) (A := (full W).T)

theorem originalRightRegularForm78
    (f : Module.End ((full W).T)ᵐᵒᵖ (full W).T) (x : (full W).T) :
    f x = f 1 * x := by
  have h := f.map_smul (MulOpposite.op x) (1 : (full W).T)
  change f (1 * x) = f 1 * x at h
  simpa only [one_mul] using h

/-- All homogeneous right endomorphisms, not only closed ones. -/
theorem originalRightRegularDegree78
    (f : Module.End ((full W).T)ᵐᵒᵖ (full W).T) (n : ℤ) :
    (∀ (q : ℤ) (x : (full W).T), x ∈ (full W).W q → f x ∈ (full W).W (n+q)) ↔
      f 1 ∈ (full W).W n := by
  constructor
  · intro h
    simpa only [add_zero] using h 0 1 (full W).valid.unit
  · intro h q x hx
    rw [originalRightRegularForm78 W f x]
    exact (full W).valid.product h hx

/-- The actual Hom differential agrees with the differential of the original adjoin. -/
theorem originalRightRegularDifferential78
    (f : Module.End ((full W).T)ᵐᵒᵖ (full W).T) (n : ℤ) (hn : f 1 ∈ (full W).W n)
    (x : (full W).T) :
    (full W).d (f x) - koszulSign k n • f ((full W).d x) =
      (originalRightRegular78 W ((full W).d (f 1))) x := by
  change (full W).d (f x) - koszulSign k n • f ((full W).d x) = (full W).d (f 1) * x
  rw [originalRightRegularForm78 W f x, originalRightRegularForm78 W f ((full W).d x),
    (full W).valid.leibniz hn x, add_sub_cancel_right]

/-- Works for every right module, in particular for each original right simple. The scalar
on the right is the original H⁰ label, not a new labelling after a derived equivalence. -/
theorem originalRightRegularSimple78 (S : Type v) [AddCommGroup S]
    [Module W.words.fragment.H0ᵐᵒᵖ S] :
    letI : Module ((full W).T)ᵐᵒᵖ S := Module.compHom S (aug W).toRingHom.op
    (∀ s : S, ∃! f : (full W).T →ₗ[((full W).T)ᵐᵒᵖ] S, f 1 = s) ∧
      ∀ (f : (full W).T →ₗ[((full W).T)ᵐᵒᵖ] S),
        (∀ x, f ((full W).d x) = 0) ∧
        (∀ (n : ℤ), n ≠ 0 → ∀ x ∈ (full W).W n, f x = 0) ∧
        (∀ z : At.cycles (full W).W (full W).d 0,
          f ((originalRightRegular78 W z.val) 1) =
            MulOpposite.op (fullH0 W ((At.boundaries (full W).W (full W).d 0).mkQ z)) • f 1) := by
  letI : Module ((full W).T)ᵐᵒᵖ S := Module.compHom S (aug W).toRingHom.op
  constructor
  · intro s
    let u : (full W).T →ₗ[((full W).T)ᵐᵒᵖ] S :=
      { toFun := fun x => MulOpposite.op x • s
        map_add' := fun x y => add_smul (MulOpposite.op x) (MulOpposite.op y) s
        map_smul' := fun b x =>
          show (b * MulOpposite.op x) • s = b • (MulOpposite.op x • s) from
            mul_smul b (MulOpposite.op x) s }
    refine ⟨u, one_smul (((full W).T)ᵐᵒᵖ) s, ?_⟩
    intro g hg
    apply LinearMap.ext
    intro x
    have e := g.map_smul (MulOpposite.op x) (1 : (full W).T)
    change g (1*x) = MulOpposite.op x • g 1 at e
    rw [one_mul, hg] at e
    exact e
  · intro f
    have read (x : (full W).T) : f x = MulOpposite.op (aug W x) • f 1 := by
      have e := f.map_smul (MulOpposite.op x) (1 : (full W).T)
      change f (1 * x) = MulOpposite.op (aug W x) • f 1 at e
      simpa only [one_mul] using e
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [read ((full W).d x), aug_d W x]
      exact zero_smul W.words.fragment.H0ᵐᵒᵖ (f 1)
    · intro n hn x hx
      rw [read x, aug_grade W hn hx]
      exact zero_smul W.words.fragment.H0ᵐᵒᵖ (f 1)
    · intro z
      rw [fullH0_mk W z]
      change f (z.val * 1) = MulOpposite.op (aug W z.val) • f 1
      simpa only [mul_one] using read z.val

#print axioms originalRightRegular78
#print axioms originalRightRegularForm78
#print axioms originalRightRegularDegree78
#print axioms originalRightRegularDifferential78
#print axioms originalRightRegularSimple78
end HigherReconstruction.PeifferBar.Adjoined
