import HigherReconstruction.HHBarCharEdges

/-! Koszul signs on suspended and unsuspended letters, without
homogeneity assumptions on an arbitrary input vector. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


def Grade (g : A → ℤ) (i : ℤ) (x : L k A) : Prop :=
  ∀ a ∈ x.support, g a = i

theorem atom_grade (g : A → ℤ) (i : A) : Grade g (g i) (letter₀ k i) := by
  intro a ha
  exact congrArg g ((Finsupp.mem_support_single a i _).mp ha).1

theorem from_word {v : V k A} (h : v ∈ Homogeneous k g p) :
    Grade g p (corestrict v) := by
  intro a ha
  have nz := Finsupp.mem_support_iff.mp ha
  rw [corestrict_coeff,coeff_eval] at nz
  have e : degree g [a] = p :=
    (Finsupp.mem_supported k _).mp h (Finsupp.mem_support_iff.mpr nz)
  simpa [degree] using e

def θ (g : A → ℤ) (p : ℤ) : Module.End k (L k A) :=
  parityLetter (fun a => p*(g a+1))

theorem theta_grade {a : L k A} (p : ℤ) (ha : Grade g q a) :
    θ g p a = koszulSign k (p*(q+1)) • a :=
  parityLetter_grade _ _ _ (fun i hi => by rw [ha i hi])

theorem theta_one (g : A → ℤ) (a : L k A) :
    θ g 1 a = -parityLetter g a := by
  induction a using letter_ind with
  | zero => simp
  | add a b h j => rw [map_add,h,j,map_add,neg_add]
  | smul r i h => rw [map_smul,h,map_smul,smul_neg]
  | basis i =>
    rw [theta_grade _ (atom_grade g i),parityLetter_grade _ _ _ (atom_grade g i),
      one_mul,← neg_sign,neg_smul]

theorem theta_zero (g : A → ℤ) (a : L k A) : θ g 0 a = a := by
  induction a using letter_ind with
  | zero => exact map_zero _
  | add a b h j => rw [map_add,h,j]
  | smul r i h => rw [map_smul,h]
  | basis i => rw [theta_grade _ (atom_grade g i),zero_mul,sign_zero,one_smul]

theorem theta_add (g : A → ℤ) (p q : ℤ) (a : L k A) :
    θ g (p+q) a = θ g p (θ g q a) := by
  induction a using letter_ind with
  | zero => simp
  | add a b h j => rw [map_add,h,j,map_add,map_add]
  | smul r i h => rw [map_smul,h,map_smul,map_smul]
  | basis i =>
    rw [theta_grade _ (atom_grade g i),theta_grade q (atom_grade g i),map_smul,
      theta_grade p (atom_grade g i),smul_smul,add_mul,koszulSign_add,mul_comm]

theorem theta_twice (g : A → ℤ) (p : ℤ) (a : L k A) : θ g p (θ g p a) = a := by
  induction a using letter_ind with
  | zero => simp
  | add a b h j => rw [map_add,map_add,h,j]
  | smul r i h => rw [map_smul,map_smul,h]
  | basis i =>
    rw [theta_grade p (atom_grade g i),map_smul,theta_grade p (atom_grade g i),
      smul_smul,sign_square,one_smul]

variable (D : RawDG k g)

theorem theta_mul (p : ℤ) (x y : L k A) :
    θ g p (D.mul x y) = D.mul (θ g p x) (θ g p y) := by
  induction x using letter_ind with
  | zero => simp
  | add x v h j => simp only [map_add,LinearMap.add_apply,h,j]
  | smul r i h => simp only [map_smul,LinearMap.smul_apply,h]
  | basis i =>
    induction y using letter_ind with
    | zero => simp
    | add x y h j => simp only [map_add,h,j]
    | smul r i h => simp only [map_smul,h]
    | basis j =>
      rw [theta_grade p (show Grade g (g i+g j+1) _ from D.mul_grade i j),
        theta_grade p (atom_grade g i),theta_grade p (atom_grade g j),
        D.mul.map_smul,LinearMap.smul_apply,map_smul,smul_smul,
        show g i+g j+1+1=(g i+1)+(g j+1) by omega,mul_add,koszulSign_add]

theorem theta_d (p : ℤ) (x : L k A) :
    θ g p (D.d x) = koszulSign k p • D.d (θ g p x) := by
  induction x using letter_ind with
  | zero => simp
  | add x y h j => simp only [map_add,h,j,smul_add]
  | smul r i h => rw [map_smul,map_smul,h,map_smul,map_smul,smul_comm]
  | basis i =>
    rw [theta_grade p (show Grade g (g i+1) _ from D.d_grade i),
      theta_grade p (atom_grade g i),map_smul,smul_smul,
      mul_add p (g i+1) 1,mul_one,koszulSign_add,mul_comm]

theorem leibniz (x y : L k A) :
    D.d (D.mul x y) = D.mul (D.d x) y + D.mul (θ g 1 x) (D.d y) := by
  induction x using letter_ind with
  | zero => simp
  | add x y h j =>
    simp only [map_add,LinearMap.add_apply,h,j]
    abel
  | smul r i h => simp only [map_smul,LinearMap.smul_apply,h,smul_add]
  | basis i =>
    rw [theta_grade 1 (atom_grade g i),one_mul,map_smul,LinearMap.smul_apply]
    exact D.leibniz i y

#print axioms theta_mul
#print axioms leibniz
end HigherReconstruction.Characteristic.DiagonalBar
