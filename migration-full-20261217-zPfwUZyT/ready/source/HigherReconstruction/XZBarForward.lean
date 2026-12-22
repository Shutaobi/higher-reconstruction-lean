import HigherReconstruction.XZBarColumns

/-!
# Forward map on every homogeneous cell and both outer actions

Four finite Laurent columns are mapped to the suspended normalized
bar via shuffle images. No infinite support is introduced.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def J (j : ℤ) : P k →ₗ[k] Outer k where
  toFun x := Lev j columnP x.1 + Lev (j-1) AP x.2.1 +
    Lev (j-1) columnH x.2.2.1 + Lev (j-2) AH x.2.2.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add];abel
  map_smul' c x := by simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add];rfl

theorem J_apply (j : ℤ) (x : P k) : J j x =
    Lev j columnP x.1 + Lev (j-1) AP x.2.1 +
    Lev (j-1) columnH x.2.2.1 + Lev (j-2) AH x.2.2.2 := rfl

@[simp] theorem J_p (n : ℕ) : J 0 (genP (k := k) n) = columnP n := by simp [genP,J_apply]
@[simp] theorem J_h (n : ℕ) : J 1 (genH (k := k) n) = columnH n := by simp [genH,J_apply]

theorem J_chain (j : ℤ) (x : P k) : barDiff (J j x) = J (j+1) (d j x) := by
  have h1 : j-1+2=j+1 := by omega
  have h2 : j+1-2=j-1 := by omega
  by_cases hj : j%2=0 <;>
    simp [J_apply,Dp,Dap,Dh,Dah,d,d₀_apply,sgn,hj,h1,h2,prev] <;> abel

theorem J_right (a j : ℤ) (x : P k) : ort a (J j x) = J (j+a) (actR a j x) := by
  have h1 : j-1+a=j+a-1 := by omega
  have h2 : j-2+a=j+a-2 := by omega
  by_cases hj : j%2=0 <;> by_cases ha : a%2=0 <;>
    simp [J_apply,ort_Lev,actR,shiftE_apply,mu,gradedMul,hj,ha,h1,h2,prev]

theorem J_Aop (j : ℤ) (x : P k) : Aop (J j x) = J (j+1) (shiftA j x) := by
  have h2 : j+1-2=j-1 := by omega
  by_cases hj : j%2=0 <;>
    simp [J_apply,Aop_Lev,AP,AH,Aop_sq,shiftA,shiftA₀_apply,sgn,hj,h2,prev] <;> rfl

theorem J_left_one (j : ℤ) (x : P k) :
    ol 1 (J j x) = J (j+1) ((shiftE (k := k) j + shiftA (k := k) j) x) := by
  have hh := J_Aop j x
  rw [Aop_apply,J_right] at hh
  rw [sub_eq_iff_eq_add.mp hh,LinearMap.add_apply,map_add,add_comm]
  simp [actR]

theorem J_left_even (m j : ℤ) (x : P k) :
    ol (2*m) (J j x) = J (j+2*m) (transP m x) := by
  have h1 : j-1+2*m=j+2*m-1 := by omega
  have h2 : j-2+2*m=j+2*m-2 := by omega
  simp [J_apply,ol_Lev,transP_apply,h1,h2]

theorem J_left (a j : ℤ) (x : P k) : ol a (J j x) = J (j+a) (actL a j x) := by
  by_cases ha : a%2=0
  · have hh : 2*(a/2)=a := by omega
    simpa only [hh,actL,if_pos ha] using J_left_even (a/2) j x
  · have hh : 1+2*(a/2)=a := by omega
    have hs : (j+2*(a/2))%2=0 ↔ j%2=0 := by omega
    have he : j+2*(a/2)+1=j+a := by omega
    have hm : mu k 1 (2*(a/2)) = 1 := by simp [mu,gradedMul]
    calc
      ol a (J j x) = ol 1 (ol (2*(a/2)) (J j x)) := by rw [ol_mul,hm,one_smul,hh]
      _ = _ := by
        rw [J_left_even,J_left_one,he,actL,if_neg ha,LinearMap.comp_apply]
        simp only [shiftE,shiftA,hs]

#print axioms J_chain
#print axioms J_left
#print axioms J_right
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
