import HigherReconstruction.ContactHochschildProject
import Mathlib.Algebra.Field.Power

/-! Graded derivations of the literal odd Laurent algebra in homogeneous
coordinates. The coefficient functional equation is evaluated on all
positive and negative exponents; checking generators only is not
assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.OddLaurent
variable {k : Type*} [Field k]

def signOn (k : Type*) [Field k] (d n : ℤ) : k := (-1:k) ^ (d*n)

theorem signOn_add (d m n : ℤ) :
    signOn k d (m+n) = signOn k d m * signOn k d n := by
  unfold signOn
  rw [mul_add,zpow_add₀ (by norm_num : (-1:k) ≠ 0)]

def DerivCoeff (d : ℤ) (F : ℤ → k) : Prop :=
  ∀ m n, F (m+n) = F m + signOn k d m * F n

theorem coeff_zero {d : ℤ} {F : ℤ → k} (h : DerivCoeff d F) : F 0 = 0 := by
  have e := h 0 0
  change _ = F 0 + ((-1:k)^(d*0))* F 0 at e
  simp at e
  exact e

theorem coeff_unique {d : ℤ} {F G : ℤ → k} (hF : DerivCoeff d F) (hG : DerivCoeff d G)
    (one : F 1 = G 1) : F = G := by
  funext n
  induction n using Int.induction_on with
  | zero => rw [coeff_zero hF,coeff_zero hG]
  | succ n ih => rw [hF,hG,ih,one]
  | pred n ih =>
    have eF := hF (-(n:ℤ)-1) 1
    have eG := hG (-(n:ℤ)-1) 1
    rw [sub_add_cancel] at eF eG
    rw [one, ih, eG] at eF
    exact add_right_cancel eF.symm

theorem even_derivCoeff (d : ℤ) (hd : Even d) (c : k) :
    DerivCoeff d (fun n => (n:k)*c) := by
  intro m n
  have e : signOn k d m = 1 := by unfold signOn; exact (hd.mul_right m).neg_one_zpow
  simp [e,Int.cast_add,add_mul]

theorem inner_derivCoeff (d : ℤ) (c : k) :
    DerivCoeff d (fun n => (1-signOn k d n)*c) := by
  intro m n
  change (1-signOn k d (m+n))*c = (1-signOn k d m)*c + signOn k d m*((1-signOn k d n)*c)
  rw [signOn_add]
  ring

theorem even_classification {d : ℤ} (hd : Even d) {F : ℤ → k} (hF : DerivCoeff d F) :
    F = fun n : ℤ => (n:k)*F 1 :=
  coeff_unique hF (even_derivCoeff d hd (F 1)) (by simp)

theorem odd_classification [CharZero k] {d : ℤ} (hd : Odd d)
    {F : ℤ → k} (hF : DerivCoeff d F) :
    F = fun n => (1-signOn k d n)*(F 1/2) := by
  apply coeff_unique hF (inner_derivCoeff d (F 1/2))
  simp only [signOn,mul_one, hd.neg_one_zpow]
  ring

/-- Reconstruct the actual coefficient-shift operator on Laurent series. -/
def degreeDeriv (d : ℤ) (F : ℤ → k) : L k →ₗ[k] L k :=
  Finsupp.lsum k fun n : ℤ => (F n) • (Finsupp.lsingle (n+d))

@[simp] theorem degreeDeriv_mono (d : ℤ) (F : ℤ → k) (n : ℤ) (x : k) :
    degreeDeriv d F (mono n x) = mono (n+d) (F n*x) := by
  let T : ℤ → k →ₗ[k] (ℤ →₀ k) := fun n => (F n) • (Finsupp.lsingle (n+d))
  change Finsupp.lsum k T (Finsupp.single n x) = Finsupp.single (n+d) (F n*x)
  rw [Finsupp.lsum_single]
  simp [T,Finsupp.smul_single,smul_eq_mul]

theorem inner_mono [CharZero k] {d : ℤ} (hd : Odd d) {F : ℤ → k} (hF : DerivCoeff d F)
    (n : ℤ) (x : k) :
    degreeDeriv d F (mono n x) =
      mono d (F 1/2) * mono n x - signOn k d n • (mono n x * mono d (F 1/2)) := by
  rw [degreeDeriv_mono]
  conv_lhs => rw [congrFun (odd_classification hd hF) n]
  simp only [mono,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.smul_single,smul_eq_mul]
  rw [add_comm d n, ← Finsupp.single_sub]
  congr 1
  ring

def parityAction (d : ℤ) : L k →ₗ[k] L k :=
  Finsupp.lsum k (fun n : ℤ => signOn k d n • Finsupp.lsingle n)

@[simp] theorem parityAction_mono (d n : ℤ) (x : k) :
    parityAction d (mono n x) = signOn k d n • mono n x := by
  let T : ℤ → k →ₗ[k] (ℤ →₀ k) := fun p => signOn k d p • Finsupp.lsingle p
  change Finsupp.lsum k T (Finsupp.single n x) = _
  rw [Finsupp.lsum_single]
  rfl

theorem degreeDeriv_mono_product {d : ℤ} {F : ℤ → k} (hF : DerivCoeff d F)
    (m n : ℤ) (x y : k) :
    degreeDeriv d F (mono m x * mono n y) =
      degreeDeriv d F (mono m x) * mono n y +
      parityAction d (mono m x) * degreeDeriv d F (mono n y) := by
  rw [show mono m x * mono n y = mono (m+n) (x*y) from AddMonoidAlgebra.single_mul_single ..]
  simp only [degreeDeriv_mono,parityAction_mono,smul_mul_assoc]
  simp only [mono,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.smul_single,smul_eq_mul]
  rw [show m+d+n=m+n+d by ring, ← add_assoc m n d, ← AddMonoidAlgebra.single_add, hF]
  congr 1
  ring

theorem odd_inner_all [CharZero k] {d : ℤ} (hd : Odd d) {F : ℤ → k} (hF : DerivCoeff d F)
    (x : L k) :
    degreeDeriv d F x =
      mono d (F 1/2) * x - parityAction d x * mono d (F 1/2) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,mul_add,add_mul]
    abel
  | single n x =>
    change degreeDeriv d F (mono n x) =
      mono d (F 1/2) * mono n x - parityAction d (mono n x) * mono d (F 1/2)
    rw [inner_mono hd hF,parityAction_mono,smul_mul_assoc]

#print axioms degreeDeriv_mono_product
#print axioms odd_inner_all
#print axioms coeff_unique
#print axioms even_classification
#print axioms odd_classification
#print axioms inner_mono
end HigherReconstruction.ContactFormal.OddLaurent
