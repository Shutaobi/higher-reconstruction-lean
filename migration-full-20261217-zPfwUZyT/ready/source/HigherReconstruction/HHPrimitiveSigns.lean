import HigherReconstruction.HHBarDifferential
import HigherReconstruction.BarConcreteLifting
import HigherReconstruction.BarDesuspension

/-!
# §4.5: the two-ended Hochschild differential is the actual suspended one

For a target bottom layer of suspended degree q=−n−1, a cochain of
total degree p=−q+j has relative suspended degree j. On normalized
coordinates the conversion factor of the two differentials is
−(−1)^j. In particular the degree-zero correction acts by **minus**
the Hochschild differential; the degree-one obstruction is tested
by **plus** the Hochschild differential. No acyclicity is used here.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap

universe u
variable {k R A B : Type u} [Field k] [Ring R] [Algebra k R]
  {h : B → ℤ} {q : ℤ}

/-- The actual V=M' in the homogeneous basis, in suspended degree q. -/
abbrev Top (k : Type u) [Field k] (h : B → ℤ) (q : ℤ) :=
  Finsupp.supported k k {b : B | h b = q}

abbrev out (k : Type u) [Field k] (h : B → ℤ) (q : ℤ) : Top k h q →ₗ[k] Letters k B :=
  (Top k h q).subtype

theorem out_weight (x : Top k h q) {b : B} (hb : b ∈ (out k h q x).support) : h b = q :=
  (Finsupp.mem_supported k x.val).mp x.property hb

variable (M : Model k A R) (D : Actions k R (Top k h q))
  (P : Words k B →ₗ[k] Letters k B) (f : Arrays k A B)

/-- Only the two unary-input bimodule action identities are requested.
The comparison for arbitrary Taylor cochains is proved below. -/
structure Ends : Prop where
  left : ∀ a : A, ∀ x : Top k h q,
    P (letter (degreeZero h (f [a])) * letter (out k h q x)) =
      -out k h q (D.left (M.proj (Finsupp.single a 1)) x)
  right : ∀ a : A, ∀ x : Top k h q,
    P (letter (out k h q x) * letter (degreeZero h (f [a]))) =
      koszulSign k q • out k h q (D.right (M.proj (Finsupp.single a 1)) x)

/-- Verify the signed identities using precisely the unshifted actions
of the projected degree-zero source letter under f, and the sign on b₂. -/
theorem ends_of_binary
    (m₂ : Letters k B →ₗ[k] Letters k B →ₗ[k] Letters k B)
    (binary : ∀ a b : B, P (word [a,b]) =
      koszulSign k (h a) • m₂ (Finsupp.single a 1) (Finsupp.single b 1))
    (l : ∀ a : A, ∀ x : Top k h q, m₂ (degreeZero h (f [a])) (out k h q x) =
      out k h q (D.left (M.proj (Finsupp.single a 1)) x))
    (r : ∀ a : A, ∀ x : Top k h q, m₂ (out k h q x) (degreeZero h (f [a])) =
      out k h q (D.right (M.proj (Finsupp.single a 1)) x)) : Ends M D P f := by
  constructor
  · intro a x
    rw [signed_binary P h m₂ binary, parityLetter_grade h (-1) _
      (fun _ hb => (degreeZero_support h _ hb).1), sign_neg_one, map_smul,
      LinearMap.smul_apply, neg_one_smul, l]
  · intro a x
    rw [signed_binary P h m₂ binary, parityLetter_grade h q _ (fun _ hb => out_weight x hb),
      map_smul, LinearMap.smul_apply, r]

variable {M D P f} {p : ℤ}

def coords (φ : cochains k (Top k h q) M.g M.u p) : Arrays k A B :=
  fun w => out k h q (φ.val (word w))

theorem coords_injective : Function.Injective (coords (M := M) (k := k)
    (h := h) (q := q) (p := p)) := by
  intro φ ψ e
  exact Subtype.ext (ext_word fun w => Subtype.ext (congrFun e w))

theorem coords_zero (M : Model k A R) (h : B → ℤ) (q p : ℤ) :
    coords (M := M) (0 : cochains k (Top k h q) M.g M.u p) = 0 := rfl

theorem empty_value (φ : cochains k (Top k h q) M.g M.u p) (hp : p ≠ 0) :
    φ.val (word []) = 0 :=
  mem_cochains.mp φ.property [] (.inr (by simp [degree, hp]))

theorem taylor_coords (φ : cochains k (Top k h q) M.g M.u p) (hp : p ≠ 0) :
    taylor (coords (M := M) φ) = (out k h q).comp φ.val := by
  apply ext_word
  intro w
  rw [taylor_word, LinearMap.comp_apply]
  cases w with
  | nil => rw [empty_value (M := M) φ hp, map_zero]
  | cons => rfl

theorem left_coords (e : Ends M D P f) (gf : Graded M.g h f)
    (φ : cochains k (Top k h q) M.g M.u p) (hp : p ≠ 0) (w : List A) :
    ((cuts w).map (onLeft P h f (coords (M := M) φ))).sum =
      -out k h q ((conv D.left M.τ φ.val) (word w)) := by
  cases w with
  | nil => simp [onLeft,conv_τ_left_nil]
  | cons a l =>
    rw [conv_τ_left]
    by_cases he : l = []
    · subst l
      rw [empty_value (M := M) φ hp, map_zero, map_zero, neg_zero]
      simp [onLeft, cuts, atoms, otherCuts, mergeFront]
    · rw [left_endpoint P h M.g f _ M.nonpos gf a l he]
      exact e.left _ _

theorem right_coords (e : Ends M D P f) (gf : Graded M.g h f)
    (φ : cochains k (Top k h q) M.g M.u p) (hp : p ≠ 0)
    (j : ℤ) (rel : p = -q+j) (w : List A) :
    ((cuts w).map (onRight P h f (coords (M := M) φ))).sum =
      koszulSign k j • out k h q
        ((conv D.right.flip (φ.val.comp (parity M.g)) M.τ) (word w)) := by
  cases w using List.reverseRecOn with
  | nil => simp [onRight,conv_τ_right_nil]
  | append_singleton l a =>
    rw [right_term]
    by_cases he : l = []
    · subst l
      rw [empty_value (M := M) φ hp, map_zero, smul_zero, map_zero, smul_zero]
      simp [onRight, cuts, atoms, otherCuts, mergeFront]
    · rw [right_endpoint P h M.g f _ M.nonpos gf l a he]
      unfold coords
      rw [e.right, map_smul, smul_smul, ← koszulSign_add]
      by_cases hw : degree M.g l = -p
      · rw [show j + degree M.g l = q by omega]
      · rw [mem_cochains.mp φ.property l (.inr hw), map_zero, map_zero, smul_zero, smul_zero]

/-- Complete signed comparison, including the empty and unary words. -/
theorem suspended_equals_bar (e : Ends M D P f) (gf : Graded M.g h f)
    (φ : cochains k (Top k h q) M.g M.u p) (hp : p ≠ 0)
    (j : ℤ) (rel : p = -q+j) :
    suspensionBoundary j P h M.b f (coords (M := M) φ) =
      (-koszulSign k j) • coords (M := M) (d M D p φ) := by
  funext w
  rw [suspensionBoundary, left_coords e gf φ hp, right_coords e gf φ hp j rel,
    taylor_coords (M := M) φ hp, Pi.smul_apply]
  simp only [coords, d_apply, delta_eq, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.add_apply, map_sub, map_add, neg_smul, smul_neg, smul_sub, smul_add]
  abel

theorem correction_sign (e : Ends M D P f) (gf : Graded M.g h f)
    (φ : cochains k (Top k h q) M.g M.u (-q)) (deep : q ≤ -2) :
    suspensionBoundary 0 P h M.b f (coords (M := M) φ) =
      -coords (M := M) (d M D (-q) φ) := by
  rw [suspended_equals_bar e gf φ (by omega) 0 (by omega), sign_zero, neg_one_smul]

theorem obstruction_sign (e : Ends M D P f) (gf : Graded M.g h f)
    (φ : cochains k (Top k h q) M.g M.u (-q+1)) (deep : q ≤ -2) :
    suspensionBoundary 1 P h M.b f (coords (M := M) φ) =
      coords (M := M) (d M D (-q+1) φ) := by
  rw [suspended_equals_bar e gf φ (by omega) 1 rfl, sign_one, neg_neg, one_smul]

#print axioms ends_of_binary
#print axioms suspended_equals_bar
#print axioms correction_sign
#print axioms obstruction_sign
end HigherReconstruction.HHPrimitive

