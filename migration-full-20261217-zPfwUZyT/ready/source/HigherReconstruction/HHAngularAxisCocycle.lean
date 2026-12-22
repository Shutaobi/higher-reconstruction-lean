import HigherReconstruction.HHAngularAxisSigns
import HigherReconstruction.DiagonalNormalFaceTest
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Graded coordinate calculus in the actual Laurent exterior algebra. -/
open HigherReconstruction.KoszulWick
open HigherReconstruction.ContactFormal.OddLaurent

theorem kparity (k : Type) [Field k] (p : ℤ) : HigherReconstruction.ContactFormal.OddLaurent.parity k p = koszulSign k p := by
  unfold HigherReconstruction.ContactFormal.OddLaurent.parity koszulSign
  by_cases h : p % 2 = 0
  · rw [if_pos h];exact (show Even p from ⟨p/2,by omega⟩).neg_one_zpow
  · rw [if_neg h];exact (show Odd p from ⟨p/2,by omega⟩).neg_one_zpow

theorem diff_degree (i : I) (w : List I) :
    Graph.diff k i (wedge k w) ∈ piece k I ((w.length:ℤ) - 1) := by
  induction w with
  | nil =>
    rw [show wedge k ([] : List I) = 1 from rfl,Graph.diff_one]
    exact Submodule.zero_mem _
  | cons j w ih =>
    rw [wedge_cons,Graph.diff_mul,List.length_cons,Nat.cast_succ,add_sub_cancel_right]
    apply Submodule.sub_mem
    · by_cases h : i = j
      · rw [h,Pi.single_eq_same,one_smul]
        exact wedge_degree _
      · rw [Pi.single_eq_of_ne h,zero_smul];exact Submodule.zero_mem _
    · have z := piece_mul (theta_one j) ih
      rwa [show 1 + ((w.length:ℤ)-1) = w.length by omega] at z

variable (P : Palette k I)

def op (c : Option I) : Module.End k (Exterior k I) := (trueRead P c).comp norm

theorem theta_op (i : I) (x : Exterior k I) : op P (some i) x = Graph.diff k i x :=
  same_theta i x

theorem Euler_op (x : Exterior k I) : op P none x = euler P x := rfl

theorem op_derivation (c : Option I) (d : ℤ) {x : Exterior k I} (y : Exterior k I)
    (hx : x ∈ piece k I d) :
    op P c (x*y) =
      op P c x * y + koszulSign k ((periodFlag c-1)*d) • (x * op P c y) := by
  cases c with
  | none =>
    rw [periodFlag,sub_self,zero_mul,sign_zero,one_smul,Euler_op,Euler_op,Euler_op,euler_mul]
  | some i =>
    have e : op P (some i) =
        (ExteriorDiff.contract (LinearMap.proj (R:=Periodic k)
          (φ:=fun _ : I => Periodic k) i)).restrictScalars k := rfl
    rw [e,periodFlag,zero_sub,neg_one_mul,
      show koszulSign k (-d) = koszulSign k d from
        sign_congr (show -d ≡ d [ZMOD 2] by unfold Int.ModEq;omega)]
    let f := LinearMap.proj (R:=Periodic k) (φ:=fun _ : I => Periodic k) i
    change ExteriorDiff.contract f (x*y) =
      ExteriorDiff.contract f x * y + _ • (x * ExteriorDiff.contract f y)
    have s : CliffordAlgebra.involute x = koszulSign k d • x := grade_piece P hx
    rw [ExteriorDiff.contract_mul,s,smul_mul_assoc,add_comm]

theorem op_basis (c : Option I) (z : P.S × ℤ) :
    op P c (P.basic z) ∈ piece k I (wt false P.g z + 1 + (periodFlag c - 1)) := by
  cases c with
  | none =>
    rw [periodFlag,sub_self,add_zero,Euler_op,euler_basis]
    exact Submodule.smul_mem _ _ (P.evenFrame.degree z)
  | some i =>
    rw [theta_op,P.basic_eq,periodFlag]
    change Graph.diff k i (period k z.2 • z.1.val) ∈ _
    rw [map_smul,← P.word_eq z.1,
      show wt false P.g z + 1 + (0-1) =
        2*z.2 + (((P.repr z.1).length:ℤ)-1) by
          simp only [wt,step,Palette.g,Palette.size];omega]
    exact shift_piece _ (diff_degree i _)

theorem op_grade (c : Option I) {d : ℤ} {x : Exterior k I} (hx : x ∈ piece k I d) :
    op P c x ∈ piece k I (d + (periodFlag c - 1)) := by
  classical
  have r := P.basic.linearCombination_repr x
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at r
  rw [← r,map_sum]
  apply Submodule.sum_mem
  intro z hz
  have e : wt false P.g z + 1 = d := P.evenFrame.support (n:=d) (x:=x) hx z hz
  rw [map_smul,← e]
  exact Submodule.smul_mem _ _ (op_basis P c z)

#print axioms op_derivation
#print axioms op_grade
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Cup recurrence on homogeneous tensors, with all Euler slots allowed. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

def upper (c : Fin n → Option I) := ∑ i, periodFlag (c i)

theorem upper_next (c : Fin (n+1) → Option I) :
    upper c = periodFlag (c 0) + upper (rest c) := by
  rw [upper,Fin.sum_univ_succ];rfl

theorem upper_reorder (c : Fin n → Option I) (σ : Equiv.Perm (Fin n)) :
    upper (c ∘ σ) = upper c :=
  Equiv.sum_comp σ (fun i => periodFlag (c i))

theorem later_succ (c : Fin (n+1) → Option I) (i : Fin n) :
    later c i.succ = later (rest c) i := by
  simp only [later,Fin.sum_univ_succ,Fin.succ_lt_succ_iff,rest,
    if_neg (not_lt_of_ge (Fin.zero_le _)),zero_add]

theorem later_zero (c : Fin (n+1) → Option I) :
    later c 0 = upper (rest c) := by
  simp only [later,Fin.sum_univ_succ,if_neg (lt_irrefl _),if_pos (Fin.succ_pos _),
    zero_add,upper,rest]

variable (P : Palette k I)
theorem order_next (c : Fin (n+1) → Option I)
    (v : Fin (n+1) → Exterior k I) {d : ℤ} (h : v 0 ∈ piece k I d) :
    signedOrder P c (letterTensor v) =
      koszulSign k ((d-1)*upper (rest c)) •
        (op P (c 0) (v 0) * signedOrder P (rest c) (letterTensor (rest v))) := by
  rw [ordered_apply,List.ofFn_succ,List.prod_cons,ordered_apply,later_zero,
    signedRead_raw _ _ _ _ d (grade_piece P h),smul_mul_assoc]
  rw [show koszulSign k (upper (rest c) * (1-d)) = koszulSign k ((d-1)*upper (rest c)) by
    rw [show upper (rest c) * (1-d) =
      ((d-1)*upper (rest c)) + 2*(upper (rest c) * (1-d)) by ring,sign_even]]
  simp only [later_succ]
  rfl

theorem order_front (c : Fin (n+1) → Option I)
    (v : Fin n → Exterior k I) {x : Exterior k I} {d : ℤ} (h : x ∈ piece k I d) :
    signedOrder P c (letterTensor (Fin.cons x v : Fin (n+1) → Exterior k I)) =
      koszulSign k ((d-1)*upper (rest c)) •
        (op P (c 0) x * signedOrder P (rest c) (letterTensor v)) := by
  rw [order_next P _ _ (d:=d) (by rw [Fin.cons_zero];exact h),Fin.cons_zero,
    show rest (Fin.cons x v : Fin (n+1) → Exterior k I) = v by
      funext i;rw [rest,Fin.cons_succ]]

theorem order_nil (c : Fin 0 → Option I) (v : Fin 0 → Exterior k I) :
    signedOrder P c (letterTensor v) = 1 := by simp [ordered_apply]

theorem order_grade (c : Fin n → Option I) :
    signedOrder P c ∈ wordFunction (regular (evenBar k I)) n (upper c) := by
  induction n with
  | zero =>
    intro e v _
    change signedOrder P c (letterTensor v) ∈ piece k I (upper c + width e)
    simp only [order_nil,upper,width,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact piece_one
  | succ n ih =>
    intro e v h
    change signedOrder P c (letterTensor v) ∈ piece k I (upper c+width e)
    rw [order_next P c v (d:=e 0) (h 0),upper_next,width_tail]
    apply Submodule.smul_mem
    have a := op_grade P (c 0) (d:=e 0) (x:=v 0) (h 0)
    have b : signedOrder P (rest c) (letterTensor (rest v)) ∈
        piece k I (upper (rest c)+width (rest e)) :=
      ih (rest c) (e:=rest e) (v:=rest v) (fun i => h i.succ)
    rw [show periodFlag (c 0) + upper (rest c) + (e 0 - 1 + width (rest e)) =
      e 0 + (periodFlag (c 0)-1) + (upper (rest c) + width (rest e)) by omega]
    exact piece_mul a b

theorem average_grade (c : Fin n → Option I) :
    average P c ∈ wordFunction (regular (evenBar k I)) n (upper c) := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro σ _
  exact upper_reorder c σ ▸ order_grade P (c ∘ σ)

#print axioms order_next
#print axioms order_grade
#print axioms average_grade
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Local cancellation of the merged first face with the left end.
Signs use the actual integer grades, including all negative periods. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
variable (P : Palette k I)

theorem initial (c : Option I) {d : ℤ} (t r : ℤ)
    {a : Exterior k I} (b y : Exterior k I) (ha : a ∈ piece k I d) :
    koszulSign k (d-1) • (koszulSign k ((d+t-1)*r) • (op P c (a*b) * y)) +
    koszulSign k ((periodFlag c+r)*d) •
      (a * (koszulSign k ((t-1)*r) • (op P c b * y))) =
    koszulSign k ((d-1)*(r+1)) • (op P c a * (koszulSign k (r*t) • (b*y))) := by
  rw [op_derivation _ _ _ _ ha,add_mul,smul_mul_assoc,mul_assoc,mul_assoc,
    mul_smul_comm,mul_smul_comm]
  simp only [smul_add,smul_smul,← koszulSign_add]
  rw [show d-1+(d+t-1)*r = (d-1)*(r+1)+r*t by ring,
    show (periodFlag c+r)*d+(t-1)*r =
      d-1+((d+t-1)*r+(periodFlag c-1)*d)+1 by ring,
    ← neg_sign,neg_smul]
  abel

theorem test_front (c : Fin (n+1) → Option I) (e : Fin (n+2) → ℤ)
    (v : Fin (n+2) → Exterior k I) (h : ∀ i, v i ∈ piece k I (e i)) :
    koszulSign k (pre e 0 + e (0 : Fin (n+1)).castSucc - 1) •
      signedOrder P c (letterTensor (collapse 0 v)) +
    koszulSign k (upper c*e 0) • (v 0 * signedOrder P c (letterTensor (rest v))) =
    koszulSign k ((e 0-1)*(upper (rest c)+1)) •
      (op P (c 0) (v 0) * (koszulSign k (upper (rest c)*rest e 0) •
        (rest v 0 * signedOrder P (rest c) (letterTensor (rest (rest v))))) ) := by
  have h1 : rest v 0 ∈ piece k I (rest e 0) := h (Fin.succ 0)
  rw [show pre e 0 = 0 by simp [pre],zero_add,
    show e (0:Fin (n+1)).castSucc = e 0 from rfl,
    collapse_head,order_front P c _ (piece_mul (h 0) h1),upper_next,
    order_next P c (rest v) h1]
  exact initial P _ _ _ _ _ (h 0)

theorem test_back (c : Fin (n+1) → Option I) (e : Fin (n+2) → ℤ)
    (v : Fin (n+2) → Exterior k I) (h : v 0 ∈ piece k I (e 0)) :
    koszulSign k (width (lead e)) •
      (signedOrder P c (letterTensor (lead v)) * v (Fin.last (n+1))) =
    koszulSign k ((e 0-1)*(upper (rest c)+1)) •
      (op P (c 0) (v 0) * (koszulSign k (width (lead (rest e))) •
        (signedOrder P (rest c) (letterTensor (lead (rest v))) * rest v (Fin.last n)))) := by
  rw [lead_tail e,width_cons,lead_tail v,order_front P c _ h,smul_mul_assoc,mul_assoc,
    mul_smul_comm,smul_smul,smul_smul,← koszulSign_add,← koszulSign_add,
    show e 0-1+width (lead (rest e))+(e 0-1)*upper (rest c) =
      (e 0-1)*(upper (rest c)+1)+width (lead (rest e)) by ring]
  rfl

theorem test_side (c : Fin (n+1) → Option I) (e : Fin (n+2) → ℤ)
    (v : Fin (n+2) → Exterior k I) (h : v 0 ∈ piece k I (e 0)) (i : Fin n) :
    koszulSign k (pre e i.succ + e i.succ.castSucc - 1) •
      signedOrder P c (letterTensor (collapse i.succ v)) =
    koszulSign k ((e 0-1)*(upper (rest c)+1)) •
      (op P (c 0) (v 0) * (koszulSign k (pre (rest e) i + rest e i.castSucc - 1) •
        signedOrder P (rest c) (letterTensor (collapse i (rest v))))) := by
  rw [pre_tail,collapse_tail,order_front P c _ h,mul_smul_comm,smul_smul,smul_smul,
    ← koszulSign_add,← koszulSign_add,
    show e i.succ.castSucc = rest e i.castSucc from rfl,
    show e 0-1+pre (rest e) i + rest e i.castSucc - 1 + (e 0-1)*upper (rest c) =
      (e 0-1)*(upper (rest c)+1)+(pre (rest e) i + rest e i.castSucc - 1) by ring]

#print axioms initial
#print axioms test_front
#print axioms test_side
#print axioms test_back
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! The actual two-ended differential on normalized words. No filtration
or exponent truncation is used, even when the Laurent degree is negative. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
variable (P : Palette k I)

theorem test_step (c : Fin (n+1) → Option I) (e : Fin (n+2) → ℤ)
    (v : Fin (n+2) → Exterior k I) (h : ∀ i, v i ∈ piece k I (e i)) :
    faceTest (upper c) (signedOrder P c) e v =
    koszulSign k ((e 0-1)*(upper (rest c)+1)) •
      (op P (c 0) (v 0) * faceTest (upper (rest c)) (signedOrder P (rest c)) (rest e) (rest v)) := by
  rw [faceTest,faceTest,Fin.sum_univ_succ]
  simp only [kparity,test_side P c e v (h 0),test_back P c e v (h 0)]
  rw [mul_add (op P (c 0) (v 0)),mul_sub (op P (c 0) (v 0)),
    smul_add,smul_sub,Finset.mul_sum,Finset.smul_sum,
    ← test_front P c e v h]
  abel

theorem test_order (c : Fin n → Option I) (e : Fin (n+1) → ℤ)
    (v : Fin (n+1) → Exterior k I) (h : ∀ i, v i ∈ piece k I (e i)) :
    faceTest (upper c) (signedOrder P c) e v = 0 := by
  induction n with
  | zero =>
    rw [faceTest]
    simp only [order_nil,upper,width,Finset.univ_eq_empty,Finset.sum_empty,
      kparity,sign_zero,zero_mul,one_smul,one_mul,mul_one,Fin.last_zero,sub_self,zero_add]
  | succ n ih =>
    rw [test_step P c e v h,ih (rest c) (rest e) (rest v) (fun i => h i.succ),
      mul_zero,smul_zero]

theorem closed_order (c : Fin n → Option I) :
    (pad (regular (evenBar k I)) (upper c) (signedOrder P c)).comp
      (delta (evenBar k I).sign n) = 0 :=
  closed_of_faceTest (order_grade P c) (test_order P c)

def faceFunctional (d : ℤ) (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I) :
    (Word k (Exterior k I) n →ₗ[k] Exterior k I) →ₗ[k] Exterior k I where
  toFun f := faceTest d f e v
  map_add' f g := by
    simp only [faceTest,LinearMap.add_apply,smul_add,mul_add,add_mul,Finset.sum_add_distrib]
    abel
  map_smul' s f := by
    have a (p : ℤ) (x : Exterior k I) :
        koszulSign k p • (s • x) = s • (koszulSign k p • x) := smul_comm _ _ _
    simp only [faceTest,LinearMap.smul_apply,RingHom.id_apply,kparity,mul_smul_comm,
      smul_mul_assoc,a,smul_add,smul_sub,Finset.smul_sum]

theorem closed_average (c : Fin n → Option I) :
    (pad (regular (evenBar k I)) (upper c) (average P c)).comp
      (delta (evenBar k I).sign n) = 0 := by
  refine closed_of_faceTest (average_grade P c) ?_
  intro e v hv
  let T := faceFunctional (upper c) e v
  change T (average P c) = 0
  rw [average,map_smul,map_sum]
  have a (σ : Equiv.Perm (Fin n)) :
      T (signedOrder P (c ∘ σ)) = 0 := by
    change faceTest (upper c) _ e v = 0
    simpa only [upper_reorder c σ] using test_order P (c ∘ σ) e v hv
  rw [Finset.sum_eq_zero (fun σ _ => a σ),smul_zero]

theorem average_cocycle (c : Fin n → Option I) :
    EMap (large (evenBar k I) n) (regular (evenBar k I)) (upper c)
        (pad (regular (evenBar k I)) (upper c) (average P c)) ∧
    (pad (regular (evenBar k I)) (upper c) (average P c)).comp
      (delta (evenBar k I).sign n) = 0 :=
  ⟨word_extension (average_grade P c),closed_average P c⟩

#print axioms test_step
#print axioms test_order
#print axioms closed_order
#print axioms closed_average
#print axioms average_cocycle
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! Integer-graded centrality obtained from the true Laurent exterior algebra;
no centrality of coefficients is postulated. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.KoszulWick

theorem move_theta (x : Exterior k I) (i : I) :
    x * theta k i = theta k i * grade x := by
  change x * theta k i = theta k i * KoszulWick.sign x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Algebra.commutes r (theta k i)
  | add x y hx hy => rw [add_mul,map_add,mul_add,hx,hy]
  | ι_mul x v ih =>
    have mv : ExteriorAlgebra.ι (Periodic k) v * theta k i =
        -(theta k i * ExteriorAlgebra.ι (Periodic k) v) :=
      eq_neg_of_add_eq_zero_left
        (ExteriorAlgebra.ι_add_mul_swap (R:=Periodic k) v (Pi.single i 1 : I → Periodic k))
    change (ExteriorAlgebra.ι (Periodic k) v * x) * theta k i =
      theta k i * KoszulWick.sign (ExteriorAlgebra.ι (Periodic k) v * x)
    rw [mul_assoc,ih,← mul_assoc,mv,map_mul,CliffordAlgebra.involute_ι,
      neg_mul,neg_mul,mul_neg,mul_assoc]

variable (P : Palette k I)
include P in
theorem move_wedge {x : Exterior k I} {d : ℤ} (h : x ∈ piece k I d) (w : List I) :
    x * wedge k w = koszulSign k (d*(w.length:ℤ)) • (wedge k w * x) := by
  induction w with
  | nil =>
    rw [show wedge k ([]:List I) = 1 from rfl,List.length_nil,Nat.cast_zero,mul_zero,
      sign_zero,one_smul,mul_one,one_mul]
  | cons i w ih =>
    rw [wedge_cons,← mul_assoc,move_theta,grade_piece P h,mul_smul_comm,smul_mul_assoc,
      mul_assoc,ih,mul_smul_comm,smul_smul,← koszulSign_add,
      List.length_cons,Nat.cast_succ,mul_assoc,show d*((w.length:ℤ)+1) = d + d*w.length by ring]

include P in
theorem move_piece {x y : Exterior k I} {d e : ℤ}
    (h : x ∈ piece k I d) (j : y ∈ piece k I e) :
    x*y = koszulSign k (d*e) • (y*x) := by
  classical
  have w := P.basic.linearCombination_repr y
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at w
  rw [← w,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have a : wt false P.g z + 1 = e := P.evenFrame.support (n:=e) (x:=y) j z hz
  have b : d*e = d*((P.repr z.1).length:ℤ)+2*(d*z.2) := by
    rw [← a]
    simp only [wt,HigherReconstruction.Characteristic.Unfold.step,Palette.g,Palette.size]
    ring
  rw [P.basic_eq]
  change x * (_ • (period k z.2 • z.1.val)) =
    koszulSign k (d*e) • ((_ • (period k z.2 • z.1.val)) * x)
  rw [← P.word_eq z.1,mul_smul_comm,mul_smul_comm,move_wedge P h,b,sign_even,
    smul_mul_assoc,smul_mul_assoc,smul_comm (period k z.2),smul_comm (P.basic.repr y z)]

#print axioms move_theta
#print axioms move_wedge
#print axioms move_piece
end HigherReconstruction.ContactFormal.HKR.CF

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
/-! All coefficients: the absolute CF first map after multiplication by
an arbitrary homogeneous Laurent exterior coefficient, including negative
periods. Its true multiplication is placed on the left. -/
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
variable (P : Palette k I)

def termWith (x : Exterior k I) (c : Fin n → Option I) :
    Word k (Exterior k I) n →ₗ[k] Exterior k I :=
  (LinearMap.mulLeft k x).comp (average P c)

theorem termWith_apply (x : Exterior k I) (c : Fin n → Option I)
    (w : Word k (Exterior k I) n) :
    termWith P x c w = x * average P c w := rfl

theorem termWith_grade {p : ℤ} {x : Exterior k I} (hx : x ∈ piece k I p)
    (c : Fin n → Option I) :
    termWith P x c ∈ wordFunction (regular (evenBar k I)) n (p + upper c) := by
  intro e v hv
  change x * average P c (letterTensor v) ∈ piece k I (p + upper c + width e)
  rw [add_assoc]
  exact piece_mul hx (average_grade P c (e:=e) (v:=v) hv)

theorem termWith_test {p : ℤ} {x : Exterior k I} (hx : x ∈ piece k I p)
    (c : Fin n → Option I) (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I)
    (hv : ∀ i, v i ∈ piece k I (e i)) :
    faceTest (p+upper c) (termWith P x c) e v =
      x * faceTest (upper c) (average P c) e v := by
  simp only [faceTest,kparity,termWith_apply,Finset.mul_sum,mul_smul_comm,mul_sub,mul_add,
    mul_assoc]
  rw [← mul_assoc x (v 0),move_piece P hx (hv 0),smul_mul_assoc,mul_assoc (v 0) x,smul_smul,
    ← koszulSign_add,show (p+upper c)*e 0 = upper c*e 0 + p*e 0 by ring]

theorem termWith_cocycle {p : ℤ} {x : Exterior k I} (hx : x ∈ piece k I p)
    (c : Fin n → Option I) :
    EMap (large (evenBar k I) n) (regular (evenBar k I)) (p + upper c)
        (pad (regular (evenBar k I)) (p + upper c) (termWith P x c)) ∧
    (pad (regular (evenBar k I)) (p + upper c) (termWith P x c)).comp
      (delta (evenBar k I).sign n) = 0 := by
  refine ⟨word_extension (termWith_grade P hx c),closed_of_faceTest (termWith_grade P hx c) ?_⟩
  intro e v hv
  rw [termWith_test P hx c e v hv,
    (closed_iff_faceTest (average_grade P c)).mp (closed_average P c) e v hv,mul_zero]

#print axioms termWith_grade
#print axioms termWith_test
#print axioms termWith_cocycle
end HigherReconstruction.ContactFormal.HKR.CF
