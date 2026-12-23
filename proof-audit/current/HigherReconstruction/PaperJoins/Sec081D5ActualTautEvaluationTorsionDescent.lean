import Mathlib.Algebra.Module.Torsion
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.TensorProduct.Basic

/-! Descent of a global-section endomorphism through the actual affine evaluation.
On a nonempty affine W of the integral resolution: R is the affine base,
S=O(W), V=Γ(U), P=U(W), r is restriction, and ev=r.liftBaseChange S.
The generic fibre input concerns ev, not the End-push whose inverse is sought. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.SectionDescent22
open scoped TensorProduct
open nonZeroDivisors
set_option autoImplicit false
universe u v w
variable {S : Type u} [CommRing S] [IsDomain S]
variable {N : Type v} [AddCommGroup N] [Module S N]
variable {P : Type w} [AddCommGroup P] [Module S P] [NoZeroSMulDivisors S P]

/-- The kernel of the generic evaluation is exactly torsion already on W.
The only generic input is injectivity after localization at S minus zero. -/
theorem ker_eq_torsion (ev : N →ₗ[S] P)
    (gen : Function.Injective (LocalizedModule.map (nonZeroDivisors S) ev)) :
    LinearMap.ker ev = Submodule.torsion S N := by
  ext x
  constructor
  · intro hx
    change ev x = 0 at hx
    let L := LocalizedModule.mkLinearMap (nonZeroDivisors S) N
    have eqL : L x = L 0 := by
      apply gen
      change LocalizedModule.map (nonZeroDivisors S) ev (LocalizedModule.mk x 1) =
        LocalizedModule.map (nonZeroDivisors S) ev (LocalizedModule.mk 0 1)
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, hx, map_zero]
    obtain ⟨b, hb⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors S) L).mp eqL
    exact ⟨b, hb.trans (smul_zero b)⟩
  · rintro ⟨b,hb⟩
    change (b : S) • x = 0 at hb
    have hzero : (b : S) • ev x = 0 := by
      rw [← ev.map_smul, hb, map_zero]
    exact (eq_zero_or_eq_zero_of_smul_eq_zero hzero).resolve_left
      (nonZeroDivisors.coe_ne_zero b)

private theorem ker_stable (ev : N →ₗ[S] P)
    (gen : Function.Injective (LocalizedModule.map (nonZeroDivisors S) ev))
    (g : Module.End S N) : LinearMap.ker ev ≤ LinearMap.ker (ev.comp g) := by
  intro x hx
  rw [ker_eq_torsion ev gen] at hx
  rcases hx with ⟨b,hb⟩
  change (b : S) • x = 0 at hb
  change ev (g x) = 0
  have hzero : (b : S) • ev (g x) = 0 := by
    rw [← ev.map_smul, ← g.map_smul, hb, map_zero, map_zero]
  exact (eq_zero_or_eq_zero_of_smul_eq_zero hzero).resolve_left (nonZeroDivisors.coe_ne_zero b)

variable {R : Type*} [CommRing R] [Algebra R S]
variable {V : Type*} [AddCommGroup V] [Module R V] [Module R P] [IsScalarTower R S P]

omit [IsDomain S] [NoZeroSMulDivisors S P] in
private theorem eval_onto (r : V →ₗ[R] P)
    (span : Submodule.span S (LinearMap.range r : Set P) = ⊤) :
    Function.Surjective (r.liftBaseChange S) :=
  LinearMap.range_eq_top.mp ((LinearMap.range_liftBaseChange S r).trans span)

/-- Send the original h through the canonical torsion quotient. No choice of
basis, no h on the local sections, and no right inverse to the push is input. -/
def descend (r : V →ₗ[R] P) (span : Submodule.span S (LinearMap.range r : Set P) = ⊤)
    (gen : Function.Injective (LocalizedModule.map (nonZeroDivisors S) (r.liftBaseChange S)))
    (h : Module.End R V) : Module.End S P :=
  let e := r.liftBaseChange S
  let g := h.baseChange S
  ((LinearMap.ker e).liftQ (e.comp g) (ker_stable e gen g)).comp
    (e.quotKerEquivOfSurjective (eval_onto r span)).symm.toLinearMap

/-- The descent acts on all restricted generators as the *given* h. -/
theorem descend_restrict (r : V →ₗ[R] P)
    (span : Submodule.span S (LinearMap.range r : Set P) = ⊤)
    (gen : Function.Injective (LocalizedModule.map (nonZeroDivisors S) (r.liftBaseChange S)))
    (h : Module.End R V) (x : V) : descend r span gen h (r x) = r (h x) := by
  let e := r.liftBaseChange S
  let g := h.baseChange S
  let w := e.quotKerEquivOfSurjective (eval_onto r span)
  let z : S ⊗[R] V := (1 : S) ⊗ₜ[R] x
  have ez : e z = r x := LinearMap.liftBaseChange_one_tmul S r x
  have inv : w.symm (r x) = (LinearMap.ker e).mkQ z := by
    calc
      _ = w.symm (e z) := congrArg w.symm ez.symm
      _ = w.symm (w ((LinearMap.ker e).mkQ z)) := rfl
      _ = _ := w.symm_apply_apply _
  change (LinearMap.ker e).liftQ (e.comp g) (ker_stable e gen g) (w.symm (r x)) = _
  rw [inv]
  change e (g z) = _
  change r.liftBaseChange S (h.baseChange S ((1:S) ⊗ₜ[R] x)) = r (h x)
  rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_one_tmul]

/-- A morphism on this chart is determined by its action on the original
sections. For h=Γ(a), this proves descent returns a|W. -/
theorem descend_unique (r : V →ₗ[R] P)
    (span : Submodule.span S (LinearMap.range r : Set P) = ⊤)
    (gen : Function.Injective (LocalizedModule.map (nonZeroDivisors S) (r.liftBaseChange S)))
    (h : Module.End R V) (b : Module.End S P) (hb : ∀ x, b (r x) = r (h x)) :
    b = descend r span gen h := by
  apply LinearMap.ext_on span
  rintro _ ⟨x,rfl⟩
  exact (hb x).trans (descend_restrict r span gen h x).symm

section Overlap
variable {T : Type*} [CommRing T] [IsDomain T] [Algebra R T]
  {Q : Type*} [AddCommGroup Q] [Module T Q] [NoZeroSMulDivisors T Q]
  [Module R Q] [IsScalarTower R T Q]

/-- Natural on every element of an overlap, not just on global-section
operators: r,r' are compatible restrictions from the common Γ(U), and σ
is the actual coefficient restriction O(W)→O(W'). -/
theorem descend_overlap (r : V →ₗ[R] P) (r' : V →ₗ[R] Q)
    (sp : Submodule.span S (LinearMap.range r : Set P) = ⊤)
    (sp' : Submodule.span T (LinearMap.range r' : Set Q) = ⊤)
    (ge : Function.Injective (LocalizedModule.map (nonZeroDivisors S) (r.liftBaseChange S)))
    (ge' : Function.Injective (LocalizedModule.map (nonZeroDivisors T) (r'.liftBaseChange T)))
    {σ : S →+* T} (ρ : P →ₛₗ[σ] Q) (res : ∀ x, ρ (r x) = r' x)
    (h : Module.End R V) (y : P) :
    ρ (descend r sp ge h y) = descend r' sp' ge' h (ρ y) := by
  let lhs : P →ₛₗ[σ] Q := ρ.comp (descend r sp ge h)
  let rhs : P →ₛₗ[σ] Q := (descend r' sp' ge' h).comp ρ
  have eq : lhs = rhs := by
    apply LinearMap.ext_on sp
    rintro _ ⟨v,rfl⟩
    change ρ (descend r sp ge h (r v)) = descend r' sp' ge' h (ρ (r v))
    rw [descend_restrict, res (h v), res v, descend_restrict]
  exact DFunLike.congr_fun eq y
end Overlap

#print axioms ker_eq_torsion
#print axioms descend_restrict
#print axioms descend_unique
#print axioms descend_overlap
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.SectionDescent22
end
