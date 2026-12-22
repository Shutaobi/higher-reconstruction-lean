import HigherReconstruction.HHBarCharSquare
import HigherReconstruction.HHBarCharKernel

/-!
# Strict classes in every degree

A pure constant cochain is closed precisely when its value is a
homogeneous closed element in the graded centre. This also applies
to the even Laurent period and to products of omitted contractions.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


namespace DG
variable {B : AlgebraBar k g} (G : DG B)

def Central (p : ℤ) (x : Letters k A) : Prop :=
  ∀ i, G.mul x (Finsupp.single i 1) =
    koszulSign k ((p+1)*(g i+1)) • G.mul (Finsupp.single i 1) x

theorem constant_symbol (p : ℤ) (x : Letters k A) (w : List A) :
    corestrict (B.diff p (put g p x) (word w)) = corestrict (B.b (put g p x (word w))) := by
  rw [B.diff_eq,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,map_sub,map_smul,put_read,B.form.counit_zero,zero_smul,
    smul_zero,sub_zero]

theorem front (p : ℤ) (x : Letters k A) (hx : ∀ a ∈ x.support, g a = p) (i : A) :
    corestrict (B.b (letter x * word [i])) =
      koszulSign k p • G.mul x (Finsupp.single i 1) := by
  simpa only [letter_single,one_smul] using G.on_two x (Finsupp.single i 1) p hx

theorem central_sign (p i : ℤ) :
    koszulSign k p * koszulSign k ((p+1)*(i+1)) = -(koszulSign k (p*i)*koszulSign k i) := by
  rw [← koszulSign_add,← koszulSign_add,neg_sign,
    show p+(p+1)*(i+1) = (p+p)+(p*i+i+1) by ring,
    koszulSign_add (p+p),koszulSign_add p p,sign_square,one_mul]

theorem symbol_single (p : ℤ) (x : Letters k A) (hx : ∀ a ∈ x.support, g a = p) (i : A) :
    corestrict (B.diff p (put g p x) (word [i])) =
      koszulSign k p • (G.mul x (Finsupp.single i 1) -
        koszulSign k ((p+1)*(g i+1)) • G.mul (Finsupp.single i 1) x) := by
  rw [constant_symbol,put_cons,word_nil,put_one,map_add,map_add,map_smul,map_smul,
    G.front p x hx,G.on_two_back,smul_sub,smul_smul,smul_smul,central_sign,neg_smul,sub_neg_eq_add]

theorem strict_iff (p : ℤ) (x : Letters k A) :
    put g p x ∈ B.cycles p ↔ (∀ a ∈ x.support, g a = p) ∧ G.d x = 0 ∧ G.Central p x := by
  constructor
  · rintro ⟨f,z⟩
    have c : Form g p (put g p x) := f
    change B.diff p (put g p x) = 0 at z
    have hx : ∀ a ∈ x.support, g a = p := by
      simpa only [read,word_nil,put_one,cogenerator,degree,List.map_nil,List.sum_nil,zero_add]
        using c.read_grade []
    refine ⟨hx,?_,?_⟩
    · have e := constant_symbol (B:=B) p x []
      rw [z,LinearMap.zero_apply,map_zero,word_nil,put_one,G.on_one] at e
      exact neg_eq_zero.mp e.symm
    intro i
    have e := G.symbol_single p x hx i
    rw [z,LinearMap.zero_apply,map_zero] at e
    have f := congrArg (fun u => koszulSign k p • u) e.symm
    simp only [smul_smul,sign_square,one_smul,smul_zero] at f
    exact sub_eq_zero.mp f
  · rintro ⟨hx,closed,central⟩
    have f := put_form g p x (letter_grade hx)
    refine ⟨f,?_⟩
    change B.diff p (put g p x) = 0
    apply (B.diff_form f).2.detect rfl (signOp_one _ _)
    apply ext_word
    intro w
    rw [LinearMap.comp_apply,LinearMap.zero_apply]
    match w with
    | [] => rw [constant_symbol,word_nil,put_one,G.on_one,closed,neg_zero]
    | [i] => rw [G.symbol_single p x hx,central i,sub_self,smul_zero]
    | i::j::w =>
      rw [constant_symbol]
      exact linear_kill (corestrict.comp B.b) (P:=fun v => 3 ≤ v.length)
        G.higher (atLeast_mono (put_min g p x (i::j::w)) (by simp))

theorem in_image (y : B.pointCycles p) (x : Letters k A) (e : y.val = letter x)
    (hx : ∀ a ∈ x.support, g a = p) (closed : G.d x = 0) (central : G.Central p x) :
    B.point p y ∈ LinearMap.range (B.chi p) := by
  let c : B.cycles p := ⟨put g p x,(G.strict_iff p x).mpr ⟨hx,closed,central⟩⟩
  refine ⟨B.cls p c,?_⟩
  rw [B.chi_mk]
  apply congrArg (B.point p)
  apply Subtype.ext
  exact (put_one g p x).trans e.symm

#print axioms strict_iff
#print axioms in_image
end DG
end HigherReconstruction.Characteristic
