import HigherReconstruction.HHBarCharTaylor
import HigherReconstruction.HHBarCharComplex
import HigherReconstruction.HHBarCharAd

/-!
# §2.4: strict constants and both endpoint twists for a dg algebra

The suspended signs are b₁(sx) = −s(dx), b₂(sx,sy) = (−1)^|sx| s(xy).
Thus the twisting letter for d+tW is −stW. This fixes the *same* sign
for all W in the exponential formula, rather than choosing signs after
computing each class.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


variable (B : AlgebraBar k g)

/-- Binary presentation in a homogeneous basis; all three assertions
are formulas on actual input basis words. -/
structure DG (B : AlgebraBar k g) where
  d : Letters k A →ₗ[k] Letters k A
  mul : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A
  one : ∀ i, read B.b [i] = -d (Finsupp.single i 1)
  two : ∀ i j, read B.b [i,j] =
    koszulSign k (g i) • mul (Finsupp.single i 1) (Finsupp.single j 1)
  higher : ∀ w, 3 ≤ w.length → read B.b w = 0

variable {B}
namespace DG
variable (G : DG B)

theorem on_one (x : Letters k A) :
    corestrict (B.b (letter x)) = -G.d x := by
  have h : corestrict.comp (B.b.comp letter) = -G.d := by
    apply Finsupp.lhom_ext
    intro i r
    rw [show Finsupp.single i r = r • Finsupp.single i (1:k) by
      rw [Finsupp.smul_single',mul_one],map_smul,map_smul]
    apply congrArg (fun z => r • z)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,letter_single,one_smul,LinearMap.neg_apply]
    exact G.one i
  exact LinearMap.congr_fun h x

theorem on_two (x y : Letters k A) (i : ℤ) (hx : ∀ a ∈ x.support, g a = i) :
    corestrict (B.b (letter x * letter y)) = koszulSign k i • G.mul x y := by
  change (corestrict.comp B.b) (letter x * letter y) = _
  rw [signed_binary (corestrict.comp B.b) g G.mul G.two,parityLetter_grade g i x hx,
    map_smul,LinearMap.smul_apply]

theorem on_two_front (x : Letters k A) (hx : ∀ a ∈ x.support, g a = 0) (i : A) :
    corestrict (B.b (letter x * word [i])) = G.mul x (Finsupp.single i 1) := by
  simpa only [letter_single,one_smul,sign_zero] using G.on_two x (Finsupp.single i 1) 0 hx

theorem on_two_back (x : Letters k A) (i : A) :
    corestrict (B.b (word [i] * letter x)) =
    koszulSign k (g i) • G.mul (Finsupp.single i 1) x := by
  have h (j : A) (hj : j ∈ (Finsupp.single i (1:k)).support) : g j = g i :=
    congrArg g ((Finsupp.mem_support_single j i _).mp hj).1
  simpa only [letter_single,one_smul] using G.on_two (Finsupp.single i 1) x (g i) h

theorem constant_cocycle (x : Letters k A) (hx : ∀ a ∈ x.support, g a = 0)
    (closed : G.d x = 0)
    (central : ∀ i : A, G.mul x (Finsupp.single i 1) =
      koszulSign k (g i+1) • G.mul (Finsupp.single i 1) x) :
    put g 0 x ∈ B.cycles 0 := by
  have f := put_form g 0 x (letter_grade hx)
  refine ⟨f,?_⟩
  change B.diff 0 (put g 0 x) = 0
  apply (B.diff_form f).2.detect rfl (signOp_one _ _)
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,B.diff_eq,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,map_sub,map_smul,put_read,B.form.counit_zero,zero_smul,smul_zero,
    sub_zero,LinearMap.zero_apply]
  match w with
  | [] => rw [word_nil,put_one,G.on_one,closed,neg_zero]
  | [i] =>
    rw [put_cons,word_nil,put_one,zero_mul,sign_zero,one_smul,map_add,map_add,G.on_two_front x hx i,
      G.on_two_back,central,← neg_sign,neg_smul,neg_add_cancel]
  | i::j::w =>
    exact linear_kill (corestrict.comp B.b) (P:=fun v => 3 ≤ v.length)
      G.higher (atLeast_mono (put_min g 0 x (i::j::w)) (by simp))

/-- The only nonzero contributions to the unary Taylor component of
the twisted differential are the ordinary differential and these
two insertions; multiple insertions have length at least three. -/
theorem twisted_unary (x y : Letters k A) (hy : ∀ a ∈ y.support, g a = 0)
    (t : k) (i : A) :
    -corestrict (B.b (word [i] - t • (letter y * word [i] + word [i] * letter x))) =
      G.d (Finsupp.single i 1) + t • (G.mul y (Finsupp.single i 1) -
        koszulSign k (g i+1) • G.mul (Finsupp.single i 1) x) := by
  rw [map_sub,map_smul,map_add,map_sub,map_smul,map_add,G.on_two_front y hy,G.on_two_back,
    show corestrict (B.b (word [i])) = _ from G.one i,← neg_sign,neg_smul,sub_neg_eq_add]
  abel

theorem letter_power (x : Letters k A) (n : ℕ) : (letter x)^n ∈ AtLeast k A n := by
  induction n with
  | zero => exact atLeast_zero _
  | succ n h => rw [pow_succ]; exact atLeast_mul h (atLeast_letter x)

include G in
theorem twisted_higher (x y : Letters k A) (i : A) (m n : ℕ) (h : 2 ≤ m+n) :
    corestrict (B.b ((letter y)^m * word [i] * (letter x)^n)) = 0 := by
  have hw : word (k:=k) [i] ∈ AtLeast k A 1 := supported_word le_rfl
  exact linear_kill (corestrict.comp B.b) (P:=fun v => 3 ≤ v.length) G.higher
    (atLeast_mono (atLeast_mul (atLeast_mul (letter_power y m) hw) (letter_power x n)) (by omega))

end DG
#print axioms DG.constant_cocycle
#print axioms DG.twisted_unary
end HigherReconstruction.Characteristic
