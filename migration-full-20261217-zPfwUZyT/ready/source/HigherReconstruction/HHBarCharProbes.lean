import HigherReconstruction.HHBarCharPath

/-!
Test paths [1,W,…,W]. The bridge is a degree-zero arrow 0→1.
The two interior terms that survive are dₜ1=tW and the adjacent
product of the bridge with W. No truncation or infinite sum occurs.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}


variable (W : Odd D) (E : StrictUnit D)

def loops (n : ℕ) : Path k A := List.replicate n (W.x,false)

def probe (n : ℕ) : Path k A := (E.e,false) :: loops W n

theorem loop_succ (n : ℕ) : loops W (n+1) = (W.x,false)::loops W n := List.replicate_succ

theorem loop_snoc (n : ℕ) : loops W (n+1) = loops W n ++ [(W.x,false)] := by
  induction n with
  | zero => rfl
  | succ n h => calc
      _ = (W.x,false) :: (loops W n ++ [(W.x,false)]) := congrArg (List.cons (W.x,false)) h
      _ = _ := rfl

theorem probe_snoc (n : ℕ) :
    probe W E (n+1) = probe W E n ++ [(W.x,false)] := by
  rw [probe,loop_snoc];rfl

theorem tensor_loops (n : ℕ) : tensor (loops W n) = letter W.x ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n h => rw [loop_succ,tensor_cons,h,pow_succ']

theorem loops_degree (n : ℕ) :
    tensor (loops W n) ∈ Homogeneous k g 0 := by
  induction n with
  | zero => exact word_grade g []
  | succ n h =>
    rw [loop_succ,tensor_cons]
    simpa using grade_mul (letter_grade W.grade) h

theorem probe_degree (n : ℕ) :
    tensor (probe W E n) ∈ Homogeneous k g (-1) := by
  rw [probe,tensor_cons]
  simpa using grade_mul (letter_grade E.grade) (loops_degree W n)

theorem end_loops (n : ℕ) : stop false (loops W n) = false := by
  induction n with
  | zero => rfl
  | succ n h => rw [loop_succ,stop,h]

theorem end_probe (n : ℕ) : stop true (probe W E n) = false := end_loops W n

theorem delay_unit : parityX g E.e = -E.e := by rw [parityX,E.theta]

theorem delay_odd : parityX g W.x = W.x := by
  rw [parityX_grade W.grade,sign_zero,one_smul]

theorem ev_neg (F : Family k A) (i j : Bool) (a : L k A) (w : Path k A) :
    ev F i ((-a,j)::w) = -ev F i ((a,j)::w) := by
  rw [ev,ev,tensor_cons,tensor_cons,map_neg,neg_mul,map_neg];rfl

theorem zero_path (w : Path k A) (j : Bool) : tensor (((0 : L k A),j)::w) = 0 := by
  rw [tensor_cons,map_zero,zero_mul]

theorem inside_cons (s i j : Bool) (F : Path k A → L k A)
    (a : L k A) (w : Path k A) :
    inside W s i F ((a,j)::w) =
    -F (((if s then W.shear i j a else D.d a),j)::w) +
    (if s then 0 else match w with
      | [] => 0
      | (b,l)::v => F ((D.mul (parityX g a) b,l)::v)) +
    inside W s j (fun v => F ((parityX g a,j)::v)) w := by
  cases w <;> rfl

variable [CharZero k]

theorem loops_inside (s : Bool) (n : ℕ) (F : Path k A → L k A)
    (hf : ∀ w, tensor w = 0 → F w = 0) : inside W s false F (loops W n) = 0 := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [loop_succ,inside_cons,delay_odd,W.shear_same,W.closed,ite_self,hf _ (zero_path _ _),
      ih _ (fun w hw => hf _ (by rw [tensor_cons,hw,mul_zero])),neg_zero,zero_add,add_zero]
    split
    · rfl
    · cases n with
      | zero => rfl
      | succ n =>
        rw [loop_succ]
        exact (show F ((D.mul W.x W.x,false)::loops W n) = 0 by
          rw [W.square,hf _ (zero_path _ _)])

omit [CharZero k] in
theorem probe_d0 (F : Family k A) :
    inside W false true (ev F true) (probe W E 0) = 0 := by
  rw [probe,show loops W 0 = [] from rfl,inside]
  simp only [Bool.false_eq_true,↓reduceIte,E.closed,ev_zero F _ _ (zero_path _ _),inside]
  simp

theorem probe_d (F : Family k A) (n : ℕ) :
    inside W false true (ev F true) (probe W E (n+1)) =
      -ev F true (loops W (n+1)) := by
  rw [probe,inside_cons,loops_inside W _ _ _ (fun w hw => ev_zero _ _ _ (by rw [tensor_cons,hw,mul_zero])),
    loop_succ,delay_unit,E.closed]
  simp only [Bool.false_eq_true,↓reduceIte,ev_zero F _ _ (zero_path _ _),
    map_neg,LinearMap.neg_apply,E.leftUnit,ev_neg,neg_zero,zero_add,add_zero]

theorem probe_t (F : Family k A) (n : ℕ) :
    inside W true true (ev F true) (probe W E n) = -ev F true (loops W (n+1)) := by
  rw [probe,inside_cons,loops_inside W _ _ _ (fun w hw => ev_zero _ _ _ (by rw [tensor_cons,hw,mul_zero])),
    loop_succ,W.shear_forward,E.rightUnit]
  simp

#print axioms probe_degree
#print axioms loops_inside
#print axioms probe_d
#print axioms probe_t
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
