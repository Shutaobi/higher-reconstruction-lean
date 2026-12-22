import HigherReconstruction.HHBarWindowBetween
import HigherReconstruction.HHPrimitiveWindowActions

/-!
# §4: the one-step kernel is precisely E^(−n)[n]

For an ordinary bottom degree −n the suspended cutoff is q=−n−1.
The one-step projection forgets the basis elements of degree q and no
others. Its linear splitting is not asserted to be an A∞ splitting.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)

open HigherReconstruction.BarStageRestriction

variable (t : Transition E M)


open HigherReconstruction.HHPrimitive
variable {c} {b q r s : ℤ} {I J K : Type u}
  {N : Model k I R} {L : Model k J R} {O : Model k K R}
  (w : Window E N q) (v : Window E L r) (z : Window E O s)


open HigherReconstruction.BarBianchi HigherReconstruction.BarConcreteLifting
variable (E) (m : ∀ a, E.m [a] = 0) (hq : q ≤ -1) (hr : r ≤ -1) (hn : q+1 ≤ -1)


theorem cutLetters_eval (g : B → ℤ) (h : q ≤ r)
    (x : Letters k (Cut.Index g q)) (a : Cut.Index g r) :
    cutLetters k g q r x a = x ⟨a.val,h.trans a.property⟩ := by
  let b : Cut.Index g q := ⟨a.val,h.trans a.property⟩
  change Cut.clip k g q (Cut.raw k g q x) b = x b
  rw [← LinearMap.comp_apply,Cut.clip_raw,LinearMap.id_apply]

theorem cutLetters_split (g : B → ℤ) (h : q ≤ r) :
    (cutLetters k g q r).comp (cutLetters k g r q) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  ext a
  rw [LinearMap.comp_apply,cutLetters_eval g h]
  change Cut.clip k g r (Cut.raw k g r x) a = x a
  rw [← LinearMap.comp_apply,Cut.clip_raw,LinearMap.id_apply]

theorem cutBetween_unary (h : q ≤ r) :
    unary (cutBetween E m hq hr h).f = cutLetters k E.g q r := by
  apply ext_letter
  intro a
  rw [unary_single]
  rfl

theorem cutBetween_surjective (h : q ≤ r) :
    Function.Surjective (unary (cutBetween E m hq hr h).f) := by
  rw [cutBetween_unary]
  intro x
  exact ⟨cutLetters k E.g r q x,LinearMap.congr_fun (cutLetters_split E.g h) x⟩

theorem cutLetters_kernel (g : B → ℤ) (q : ℤ) :
    LinearMap.ker (cutLetters k g q (q+1)) = Top k (Cut.grade g q) q := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker]
  constructor
  · intro e
    apply (Finsupp.mem_supported k _).mpr
    intro a ha
    have ha' := a.property
    change g a.val = q
    by_contra ne
    let b : Cut.Index g (q+1) := ⟨a.val,by omega⟩
    have hb := cutLetters_eval g (show q ≤ q+1 by omega) x b
    rw [e,Finsupp.zero_apply] at hb
    exact Finsupp.mem_support_iff.mp ha hb.symm
  · intro hx
    ext b
    rw [cutLetters_eval g (by omega),Finsupp.zero_apply]
    by_contra hn
    have eq : g b.val = q := (Finsupp.mem_supported k _).mp hx (Finsupp.mem_support_iff.mpr hn)
    have hb := b.property
    omega

theorem cutBetween_kernel :
    LinearMap.ker (unary (cutBetween E m hq hn (Int.le_add_one (le_refl q))).f) =
      Top k (Cut.model E m hq).g q := by
  rw [cutBetween_unary]
  exact cutLetters_kernel E.g q

noncomputable def cutKernelIso :
    Top k E.g q ≃ₗ[k] LinearMap.ker (unary (cutBetween E m hq hn (Int.le_add_one (le_refl q))).f) :=
  (Cut.top E m hq).trans (LinearEquiv.ofEq _ _ (cutBetween_kernel E m hq hn).symm)

theorem cutKernelIso_val (x : Top k E.g q) :
    (cutKernelIso E m hq hn x).val = unary (Cut.down k E.g q) (out k E.g q x) := rfl

theorem cutKernel_exact (x : Letters k (Cut.Index E.g q)) :
    unary (cutBetween E m hq hn (Int.le_add_one (le_refl q))).f x = 0 ↔
      ∃ y : Top k E.g q, unary (Cut.down k E.g q) (out k E.g q y) = x := by
  constructor
  · intro hx
    obtain ⟨y,e⟩ := (cutKernelIso E m hq hn).surjective ⟨x,hx⟩
    exact ⟨y,congrArg Subtype.val e⟩
  · rintro ⟨y,rfl⟩
    exact (cutKernelIso E m hq hn y).property

#print axioms cutBetween_surjective
#print axioms cutBetween_kernel
#print axioms cutKernelIso
#print axioms cutKernel_exact
end HigherReconstruction.HHBarMap.DGSide


