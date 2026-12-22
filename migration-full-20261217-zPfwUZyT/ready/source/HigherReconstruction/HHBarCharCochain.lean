import HigherReconstruction.HHBarConvolution
import HigherReconstruction.BarDesuspension

/-!
# §2.3: suspended Hochschild cochains, including arity zero

A cochain of Hochschild degree p+1 is a degree-p coderivation of the
tensor coalgebra. Degrees of basis letters are arbitrary integers: the
nonpositive assumption used in §4 is absent. The graded commutator is
shown to preserve the actual coalgebra identity with the Koszul sign.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}

abbrev Op (k A : Type*) [Field k] := Words k A →ₗ[k] Words k A

variable {D E : Op k A}

def signOp (g : A → ℤ) (p : ℤ) : Op k A := parity (fun a => p * g a)

theorem signOp_word (g : A → ℤ) (p : ℤ) (w : List A) :
    signOp (k:=k) g p (word w) = koszulSign k (p * degree g w) • word w := by
  have h : degree (fun a => p*g a) w = p*degree g w := by
    induction w with
    | nil => simp [degree]
    | cons a w h => simp [degree,mul_add]; exact h
  rw [signOp,parity_word,h]

theorem signOp_one (g : A → ℤ) (p : ℤ) : signOp (k:=k) g p 1 = 1 := parity_one _

theorem signOp_add (g : A → ℤ) (p q : ℤ) :
    (signOp (k:=k) g p).comp (signOp g q) = signOp g (p+q) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,signOp_word,map_smul,signOp_word,signOp_word,
    smul_smul,add_mul,koszulSign_add,mul_comm]

theorem signOp_grade {x : Words k A} {i : ℤ} (p : ℤ) (h : x ∈ Homogeneous k g i) :
    signOp g p x = koszulSign k (p*i) • x := by
  apply parity_grade
  apply (Finsupp.mem_supported k _).mpr
  intro w hw
  have e : degree g (FreeMonoid.toList w) = i := (Finsupp.mem_supported k x).mp h hw
  change degree (fun a => p*g a) (FreeMonoid.toList w) = p*i
  rw [← e]
  clear e
  generalize FreeMonoid.toList w = l
  induction l with
  | nil => simp [degree]
  | cons a w h => simp [degree,mul_add]; exact h

theorem sign_square (i : ℤ) : koszulSign k i * koszulSign k i = 1 := by
  unfold koszulSign; split <;> simp

def Form (g : A → ℤ) (p : ℤ) (D : Op k A) : Prop :=
  (∀ w, D (word w) ∈ Homogeneous k g (degree g w+p)) ∧ Relative LinearMap.id (signOp g p) D

theorem Form.grade (h : Form g p D) {x : Words k A} {i : ℤ} (hx : x ∈ Homogeneous k g i) :
    D x ∈ Homogeneous k g (i+p) := by
  apply map_mem_of_single
  intro w hw
  have e : degree g (FreeMonoid.toList w) = i := (Finsupp.mem_supported k x).mp hx hw
  rw [← e]
  exact h.1 _

theorem Form.sign (h : Form g q E) (p : ℤ) :
    (signOp g p).comp E = koszulSign k (p*q) • (E.comp (signOp g p)) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,signOp_grade _ (h.1 w),LinearMap.smul_apply,
    LinearMap.comp_apply,signOp_word,map_smul,smul_smul,mul_add,koszulSign_add,mul_comm]

def comm (p q : ℤ) (D E : Op k A) : Op k A :=
  D.comp E - koszulSign k (p*q) • E.comp D

def twice (g : A → ℤ) (p : ℤ) (D : Op k A) : Biwords k A →ₗ[k] Biwords k A :=
  TensorProduct.map D LinearMap.id + TensorProduct.map (signOp g p) D

theorem tm_sub_left (D E F : Op k A) :
    TensorProduct.map (D - E) F = TensorProduct.map D F - TensorProduct.map E F := by
  apply TensorProduct.ext'
  intro x y
  simp only [TensorProduct.map_tmul,LinearMap.sub_apply,TensorProduct.sub_tmul]

theorem tm_sub_right (D E F : Op k A) :
    TensorProduct.map D (E - F) = TensorProduct.map D E - TensorProduct.map D F := by
  apply TensorProduct.ext'
  intro x y
  simp only [TensorProduct.map_tmul,LinearMap.sub_apply,TensorProduct.tmul_sub]

theorem twice_comm (hd : Form g p D) (he : Form g q E) :
    (twice g p D).comp (twice g q E) -
      koszulSign k (p*q) • (twice g q E).comp (twice g p D) =
    twice g (p+q) (comm p q D E) := by
  unfold twice comm
  simp only [LinearMap.add_comp,LinearMap.comp_add,← TensorProduct.map_comp,
    LinearMap.id_comp,LinearMap.comp_id,signOp_add,he.sign p,hd.sign q,
    show q*p = p*q from mul_comm _ _,show q+p = p+q from add_comm _ _,
    TensorProduct.map_smul_left,TensorProduct.map_smul_right,tm_sub_left,
    tm_sub_right,smul_add,smul_smul,sign_square,one_smul]
  abel

theorem Form.comm (hd : Form g p D) (he : Form g q E) :
    Form g (p+q) (comm p q D E) := by
  constructor
  · intro w
    have u := hd.grade (he.1 w)
    have v := he.grade (hd.1 w)
    rw [add_assoc,add_comm q p] at u
    rw [add_assoc] at v
    exact Submodule.sub_mem _ u (Submodule.smul_mem _ _ v)
  · have a : deconcat.comp D = (twice g p D).comp deconcat := hd.2
    have b : deconcat.comp E = (twice g q E).comp deconcat := he.2
    change deconcat.comp (Characteristic.comm p q D E) = (twice g (p+q) _).comp deconcat
    rw [← twice_comm hd he,Characteristic.comm,LinearMap.comp_sub,LinearMap.comp_smul,
      ← LinearMap.comp_assoc,a,← LinearMap.comp_assoc,b,LinearMap.comp_assoc,b,
      LinearMap.comp_assoc (f:=D),a,LinearMap.sub_comp,LinearMap.smul_comp,
      LinearMap.comp_assoc,LinearMap.comp_assoc]

#print axioms twice_comm
#print axioms Form.comm
end HigherReconstruction.Characteristic
