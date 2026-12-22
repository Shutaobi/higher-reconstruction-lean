import HigherReconstruction.HRFormsExterior
import HigherReconstruction.HRFormsCurv

/-! The apparently infinite exterior array of the completed tensor
product is canonically finite in each simplex. The bound concerns
exterior degree only; the polynomial degree in each weight may grow
arbitrarily. In particular our MC test imposes no extra conditions
coming from full Forms-valued outputs in degrees greater than n. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k] {n : ℕ}
set_option maxHeartbeats 410000

theorem Tower.zero_high (G : Tower k) (e : ℤ) (he : (n:ℤ)<e)
    (v : G.Limit (piece k n e)) : v = 0 := by
  apply Subtype.ext
  funext m
  change v.val m = 0
  generalize v.val m = y
  induction y with
  | zero => rfl
  | add _ _ h₁ h₂ => rw [h₁,h₂,zero_add]
  | tmul a b =>
    have hb : b = 0 := Subtype.ext (Hom.above b.property he)
    rw [hb,TensorProduct.tmul_zero]

theorem Pair.value_high (B : Pair k) (q e f : ℤ) (h : (n:ℤ)<e+f)
    (x : B.left.Limit (piece k n e)) (y : B.right.Limit (piece k n f)) :
    B.value q e f x y = 0 := by
  obtain ⟨z,hz,_⟩ := B.value_degree q e f x y
  rw [← hz,B.out.zero_high (e+f) h z,map_zero]

theorem Tower.d_high (G : Tower k) (a : ℕ) (ha : n<a+1)
    (x : G.Limit (piece k n a)) :
    changeForm G.G G.down (d k n)
      (changeForm (U:=↥(piece k n a)) (V:=Forms k n) G.G G.down (piece k n a).subtype x) = 0 := by
  have h : (d k n).comp (piece k n a).subtype = 0 := by
    apply LinearMap.ext
    intro w
    exact (Hom.diff w.property).above (by omega)
  rw [changeForm_comp,h]
  apply Subtype.ext; funext m
  change _ = 0
  rw [changeForm_at,LinearMap.lTensor_zero,LinearMap.zero_apply]

namespace Ops
variable (A : Ops k)

theorem high_slot (x : A.Zero n) (a : ℕ) (ha : n<a) : x a = 0 :=
  (A.D (-(a:ℤ)+1)).zero_high a (by omega) (x a)

def bounded (n : ℕ) : A.Zero n ≃
    (∀ a : Fin (n+1), (A.D (-(a.val:ℤ)+1)).Limit (piece k n a.val)) where
  toFun x a := x a.val
  invFun y a := if h : a<n+1 then y ⟨a,h⟩ else 0
  left_inv x := by
    funext a
    dsimp only
    by_cases h : a<n+1
    · rw [dif_pos h]
    · rw [dif_neg h,high_slot A x a (by omega)]
  right_inv y := by
    funext a
    dsimp only
    rw [dif_pos a.isLt]

theorem vertical_high (x : A.Zero n) (f : ℕ) (hf : n<f) :
    A.vertical x f = 0 := by
  cases f with
  | zero => rfl
  | succ a =>
    rw [vertical,Chain.verticalPart,LinearMap.smul_apply,read]
    dsimp only [unary]
    rw [Tower.d_high (A.D (-(a:ℤ)+1)) a hf (x a),smul_zero,map_zero]

theorem term_high (x : A.Zero n) (f : ℕ) (hf : n<f) (i : Fin (f+1)) :
    A.term x f i = 0 := by
  rw [term,Pair.value_high _ _ (i.val:ℤ) ((f-i.val:ℕ):ℤ)
    (n:=n) (by omega),map_zero]

theorem curv_high (x : A.Zero n) (f : ℕ) (hf : n<f) :
    A.curv x f = 0 := by
  have he : A.horizontal x f = 0 := by
    rw [horizontal,read,high_slot A x f hf,map_zero,map_zero]
  rw [curv,he,vertical_high A x f hf,Finset.sum_eq_zero (fun i _ =>
    term_high A x f hf i),smul_zero,zero_add,zero_add]

theorem finite_iff (x : A.Zero n) :
    A.MC x ↔ ∀ f : Fin (n+1), A.curv x f.val = 0 := by
  refine ⟨fun h f => h f.val,?_⟩
  intro h f
  by_cases hf : f<n+1
  · exact h ⟨f,hf⟩
  · exact A.curv_high x f (by omega)

#print axioms Tower.zero_high
#print axioms Pair.value_high
#print axioms Tower.d_high
#print axioms bounded
#print axioms curv_high
#print axioms finite_iff
end Ops
end HigherReconstruction.HRForms
end
