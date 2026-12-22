import HigherReconstruction.PeifferTwoTerm
import HigherReconstruction.FixedPhiStages

/-!
# A strict two-term arrow induces the labeled first-section comparison

No isomorphism of minimal models or class-transport formula is supplied.
A strict arrow has degree zero and −1 maps, commutes with ∂, and preserves
the degree-zero product and the two mixed products. We push an actual pair
of lifts across the arrow. The induced map on degree −1 cohomology is
computed by restricting to the kernel, not prescribed as a bimodule map.
-/

noncomputable section
namespace HigherReconstruction.TwoTerm

open PeifferLinear PeifferBridge FixedPhi

variable {k A B Λ Γ U V C D M N : Type*} [Field k] [Ring A] [Ring B] [Ring Λ] [Ring Γ]
  [AddCommGroup U] [AddCommGroup V] [Algebra k A] [Algebra k B] [Algebra k Λ]
  [Algebra k Γ] [Module k U] [Module k V]

structure StrictMap (X : Extension k A Λ U) (Y : Extension k B Γ V) where
  even : Λ →ₐ[k] Γ
  odd : U →ₗ[k] V
  chain : ∀ u, Y.bd (odd u) = even (X.bd u)
  left : ∀ z u, odd (X.act.L z u) = Y.act.L (even z) (odd u)
  right : ∀ z u, odd (X.act.R z u) = Y.act.R (even z) (odd u)

namespace StrictMap

variable {X : Extension k A Λ U} {Y : Extension k B Γ V}
  (f : StrictMap X Y)

def mapPair : Λ × U →ₗ[k] Γ × V := f.even.toLinearMap.prodMap f.odd

theorem pair_apply (z : Λ × U) : f.mapPair z = (f.even z.1, f.odd z.2) := rfl

theorem map_d (z : Λ × U) : f.mapPair (d X z) = d Y (f.mapPair z) := by
  simp only [pair_apply, d_apply, f.chain, map_zero]

theorem map_μ (x y : Λ × U) : f.mapPair (μ X x y) = μ Y (f.mapPair x) (f.mapPair y) := by
  simp only [pair_apply, μ_apply, map_add, map_mul, f.left, f.right]

theorem map_unit : f.mapPair unit = unit := by
  simp [pair_apply, unit]

def onKernel : LinearMap.ker X.bd →ₗ[k] LinearMap.ker Y.bd :=
  (f.odd.comp (LinearMap.ker X.bd).subtype).codRestrict (LinearMap.ker Y.bd) (by
    intro u
    have hu : X.bd u.val = 0 := u.property
    change Y.bd (f.odd u.val) = 0
    rw [f.chain, hu, map_zero])

/-- Compatibility with the specified map on H⁰. -/
def Over (φ : A ≃ₐ[k] B) : Prop := ∀ z, Y.q (f.even z) = φ (X.q z)

variable {φ : A ≃ₐ[k] B}

/-- Pushing σ and v through f, after precomposition with φ⁻¹. -/
def push (hφ : f.Over φ) (t : X.Choice) : Y.Choice where
  σ := f.even.toLinearMap.comp (t.σ.comp φ.symm.toLinearMap)
  lift i := by
    change Y.q (f.even (t.σ (φ.symm i))) = i
    rw [hφ _, t.lift, φ.apply_symm_apply]
  unital := by
    change f.even (t.σ (φ.symm 1)) = 1
    rw [map_one, t.unital, map_one]
  v := (t.v.compl₁₂ φ.symm.toLinearMap φ.symm.toLinearMap).compr₂ f.odd
  defect i j := by
    change Y.bd (f.odd (t.v (φ.symm i) (φ.symm j))) =
      f.even (t.σ (φ.symm i)) * f.even (t.σ (φ.symm j)) - f.even (t.σ (φ.symm (i*j)))
    rw [f.chain, t.defect, map_sub, map_mul f.even, map_mul φ.symm]
  normL i := by
    change f.odd (t.v (φ.symm 1) (φ.symm i)) = 0
    rw [map_one, t.normL, map_zero]
  normR i := by
    change f.odd (t.v (φ.symm i) (φ.symm 1)) = 0
    rw [map_one, t.normR, map_zero]

theorem push_σ (hφ : f.Over φ) (t : X.Choice) (i : B) :
    (f.push hφ t).σ i = f.even (t.σ (φ.symm i)) := rfl

theorem push_v (hφ : f.Over φ) (t : X.Choice) (i j : B) :
    (f.push hφ t).v i j = f.odd (t.v (φ.symm i) (φ.symm j)) := rfl

theorem push_gamma (hφ : f.Over φ) (t : X.Choice) (x y z : B) :
    gamma Y.act (f.push hφ t).σ (fun i j => (f.push hφ t).v i j) x y z =
      f.odd (gamma X.act t.σ (fun i j => t.v i j) (φ.symm x) (φ.symm y) (φ.symm z)) := by
  simp only [gamma, f.push_σ, f.push_v, map_mul, map_add, map_sub, f.left, f.right]

variable [CommRing C] [CommRing D] [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module C M] [Module D N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {s : X.Choice} {r : Y.Choice}
  (p : Coefficients X s a) (q : Coefficients Y r b)

/-- The induced degree −1 linear map in coefficient coordinates. -/
def onCoeff : M →ₗ[k] N :=
  q.e.toLinearMap.comp (f.onKernel.comp p.e.symm.toLinearMap)

theorem coeff_ι (u : M) : ι q (f.onCoeff p q u) = f.odd (ι p u) := by
  change (q.e.symm (q.e (f.onKernel (p.e.symm u)))).val = _
  rw [q.e.symm_apply_apply]
  rfl

theorem coeff_left (hφ : f.Over φ) (x : A) (u : M) :
    f.onCoeff p q (a.left x u) = b.left (φ x) (f.onCoeff p q u) := by
  have hi : Function.Injective (ι q) :=
    fun _ _ h => q.e.symm.injective (Subtype.ext h)
  apply hi
  change ι q (f.onCoeff p q (a.L x u)) = ι q (b.L (φ x) (f.onCoeff p q u))
  rw [f.coeff_ι, ← ι_left p s, f.left, ← ι_left q (f.push hφ s), f.push_σ,
    φ.symm_apply_apply, f.coeff_ι]

theorem coeff_right (hφ : f.Over φ) (u : M) (x : A) :
    f.onCoeff p q (a.right u x) = b.right (f.onCoeff p q u) (φ x) := by
  have hi : Function.Injective (ι q) :=
    fun _ _ h => q.e.symm.injective (Subtype.ext h)
  apply hi
  change ι q (f.onCoeff p q (a.R u x)) = ι q (b.R (f.onCoeff p q u) (φ x))
  rw [f.coeff_ι, ← ι_right p s, f.right, ← ι_right q (f.push hφ s), f.push_σ,
    φ.symm_apply_apply, f.coeff_ι]

def coeffEquiv (hφ : f.Over φ) (h : Function.Bijective (f.onCoeff p q)) :
    CoefficientEquiv φ a.left a.right b.left b.right where
  e := (LinearEquiv.ofBijective (f.onCoeff p q) h).toAddEquiv
  left := f.coeff_left p q hφ
  right := f.coeff_right p q hφ

variable [SMulCommClass C k M] [SMulCommClass D k N]

/-- For the pushed choice there is literal cochain equality. -/
theorem pushed_cycle (hφ : f.Over φ) (h : Function.Bijective (f.onCoeff p q)) (t : X.Choice) :
    (f.coeffEquiv p q hφ h).push3 (p.cycle t).val = (q.cycle (f.push hφ t)).val := by
  funext i j l
  change f.onCoeff p q ((p.cycle t).val (φ.symm i) (φ.symm j) (φ.symm l)) =
    (q.cycle (f.push hφ t)).val i j l
  rw [p.cycle_formula, q.cycle_formula]
  unfold onCoeff
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, p.e.symm_apply_apply]
  apply congrArg q.e
  exact Subtype.ext (f.push_gamma hφ t i j l).symm

theorem pushed_minimal (hφ : f.Over φ) (h : Function.Bijective (f.onCoeff p q))
    (t : X.Choice) :
    (f.coeffEquiv p q hφ h).push3 (minimal p t).val =
      (minimal q (f.push hφ t)).val := by
  have he := f.pushed_cycle p q hφ h t
  change (f.coeffEquiv p q hφ h).push3 (-(p.cycle t).val) =
    -(q.cycle (f.push hφ t)).val
  rw [← he]
  funext i j l
  simp only [CoefficientEquiv.push3, Pi.neg_apply, map_neg]

/-- For arbitrary comparison lifts one needs a normalized binary
correction. It is obtained from independence and the actual quotient,
rather than supplied in the edge data. -/
theorem binary_exists (hφ : f.Over φ) (h : Function.Bijective (f.onCoeff p q))
    {x : a.cycles} {y : b.cycles} (hx : Comparison p x) (hy : Comparison q y) :
    ∃ g : B → B → N, Normal2 k g ∧
      d2 b.left b.right g = (f.coeffEquiv p q hφ h).push3 x.val - y.val := by
  let t := f.push hφ hx.extract
  have he : (f.coeffEquiv p q hφ h).push3 x.val = (minimal q t).val :=
    (congrArg (fun z : a.cycles => (f.coeffEquiv p q hφ h).push3 z.val)
      hx.recover_ternary).trans (f.pushed_minimal p q hφ h hx.extract)
  have hb : b.kappa (minimal q t) = b.kappa y :=
    ((canonical q t).all_choices r).trans (hy.all_choices r).symm
  rw [FixedPhi.Actions.kappa, FixedPhi.Actions.kappa, Submodule.mkQ_apply,
    Submodule.mkQ_apply, Submodule.Quotient.eq] at hb
  rw [he]
  exact hb

/-- Strict two-term dg arrow with bijective cohomology maps ⇒ first
minimal isomorphism, inducing exactly φ. -/
def toFirstIso (hφ : f.Over φ) (h : Function.Bijective (f.onCoeff p q))
    {x : a.cycles} {y : b.cycles} (hx : Comparison p x) (hy : Comparison q y) :
    FirstIso x y where
  h0 := φ
  unary := f.coeffEquiv p q hφ h
  kcomm := fun r m => map_smul (f.onCoeff p q) r m
  binary := Classical.choose (f.binary_exists p q hφ h hx hy)
  normal := (Classical.choose_spec (f.binary_exists p q hφ h hx hy)).1
  arity3 := (Classical.choose_spec (f.binary_exists p q hφ h hx hy)).2

theorem toFirstIso_h0 (hφ : f.Over φ) (h : Function.Bijective (f.onCoeff p q))
    {x : a.cycles} {y : b.cycles} (hx : Comparison p x) (hy : Comparison q y) :
    (f.toFirstIso p q hφ h hx hy).h0 = φ := rfl

/-- When the first models are computed from the extensions themselves,
no comparison witness is needed. -/
def canonicalEdge (hφ : f.Over φ) (h : Function.Bijective (f.onCoeff p q))
    (t : X.Choice) (u : Y.Choice) : FirstIso (minimal p t) (minimal q u) :=
  f.toFirstIso p q hφ h (canonical p t) (canonical q u)

end StrictMap
end HigherReconstruction.TwoTerm
end
#print axioms HigherReconstruction.TwoTerm.StrictMap.map_d
#print axioms HigherReconstruction.TwoTerm.StrictMap.map_μ
#print axioms HigherReconstruction.TwoTerm.StrictMap.push_gamma
#print axioms HigherReconstruction.TwoTerm.StrictMap.coeffEquiv
#print axioms HigherReconstruction.TwoTerm.StrictMap.pushed_minimal
#print axioms HigherReconstruction.TwoTerm.StrictMap.binary_exists
#print axioms HigherReconstruction.TwoTerm.StrictMap.toFirstIso
#print axioms HigherReconstruction.TwoTerm.StrictMap.canonicalEdge
