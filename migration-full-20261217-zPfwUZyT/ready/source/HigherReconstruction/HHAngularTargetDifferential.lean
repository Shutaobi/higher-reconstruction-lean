import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.Curry
import HigherReconstruction.HHAngularTargetWords
import HigherReconstruction.OddRoofConvolution
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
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
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.BarAdjacent HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic (ArrayGraded)
open HigherReconstruction.OddRoof HigherReconstruction.ContactFormal
open scoped Classical
variable (P : Palette k I)

open HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.HHBarMap (ext_word)
open HigherReconstruction.OddRoof.Taylor (dg₀ coordMul_at)
open HigherReconstruction.OddRoof.Taylor.Twist (eps eps_word boundary eps_δ)

/-! The tensor in the true bar, before dividing out scalar slots.
It takes arbitrary algebra inputs, so multiplication at a merged
slot is a single linear operation rather than a basis choice. -/

def rawTensor (n : ℕ) :
    MultilinearMap k (fun _ : Fin n => Exterior k I) (Words k (Atom P)) :=
  (MultilinearMap.mkPiAlgebraFin k n (Words k (Atom P))).compLinearMap
    (fun _ => letter.comp P.basic.repr.toLinearMap)

theorem rawTensor_prod (v : Fin n → Exterior k I) :
    rawTensor P n v = (List.ofFn fun i => letter (P.basic.repr (v i))).prod := rfl

theorem rawTensor_empty (v : Fin 0 → Exterior k I) : rawTensor P 0 v = 1 := by
  rw [rawTensor_prod,List.ofFn_zero,List.prod_nil]

theorem rawTensor_next (v : Fin (n+1) → Exterior k I) :
    rawTensor P (n+1) v = letter (P.basic.repr (v 0)) * rawTensor P n (rest v) := by
  rw [rawTensor_prod,List.ofFn_succ,List.prod_cons,rawTensor_prod]
  rfl

theorem rawTensor_cons (x : Exterior k I) (v : Fin n → Exterior k I) :
    rawTensor P (n+1) (Fin.cons x v) = letter (P.basic.repr x) * rawTensor P n v := by
  rw [rawTensor_next,Fin.cons_zero]
  congr 2

theorem rawTensor_last (v : Fin (n+1) → Exterior k I) :
    rawTensor P (n+1) v = rawTensor P n (lead v) * letter (P.basic.repr (v (Fin.last n))) := by
  rw [rawTensor_prod,List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,rawTensor_prod]
  rfl

theorem rawTensor_basis (v : Fin n → Atom P) :
    rawTensor P n (P.basic ∘ v) = word (List.ofFn v) := by
  induction n with
  | zero => rw [rawTensor_empty,List.ofFn_zero,word_nil]
  | succ n ih =>
    rw [rawTensor_next,Function.comp_apply,Module.Basis.repr_self,letter_single,one_smul,
      show rest (P.basic ∘ v) = P.basic ∘ rest v by rfl,ih,← word_append,List.ofFn_succ]
    rfl

theorem evaluate_bar (f : ∀ n, Eval k I n) (v : Fin n → Exterior k I) :
    eps (array P f) (rawTensor P n v) = P.basic.repr (f n (letterTensor v)) := by
  have h : (eps (array P f)).compMultilinearMap (rawTensor P n) =
      P.basic.repr.toLinearMap.compMultilinearMap (evalML (f n)) := by
    refine Module.Basis.ext_multilinear (fun _ => P.basic) (fun w => ?_)
    change eps (array P f) (rawTensor P n (P.basic ∘ w)) =
      P.basic.repr (f n (letterTensor (P.basic ∘ w)))
    rw [rawTensor_basis,eps_word,array_ofFn]
  exact DFunLike.congr_fun h v

theorem theta_basis {p : ℤ} {x : Exterior k I} (hx : x ∈ piece k I p) (d : ℤ) :
    θ (wt false P.g) d (P.basic.repr x) = koszulSign k (d*p) • P.basic.repr x := by
  have e : Grade (wt false P.g) (p-1) (P.basic.repr x) := by
    intro z hz
    have h : wt false P.g z + 1 = p := P.evenFrame.support hx z hz
    omega
  rw [theta_grade d e,sub_add_cancel]

theorem mul_basis (x y : Exterior k I) :
    (dg₀ P).mul (P.basic.repr x) (P.basic.repr y) = P.basic.repr (x*y) := by
  change Taylor.coordMul P.basic (P.basic.repr x) (P.basic.repr y) = _
  rw [coordMul_at,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

theorem b_step {p : ℤ} {x : Exterior k I} (h : x ∈ piece k I p) (w : Words k (Atom P)) :
    (dg₀ P).b (letter (P.basic.repr x)*w) =
      koszulSign k (p-1) • (HigherReconstruction.Characteristic.DiagonalBar.left (dg₀ P) (P.basic.repr x) w +
        letter (P.basic.repr x) * (dg₀ P).b w) := by
  rw [b_first,show (dg₀ P).d = 0 from rfl,LinearMap.zero_apply,map_zero,
    zero_mul,neg_zero,theta_basis P h,one_mul,
    show koszulSign k p = -koszulSign k (p-1) by rw [neg_sign,sub_add_cancel],
    left_smul,map_smul,smul_mul_assoc,neg_smul,neg_smul,
    zero_sub,neg_neg,sub_neg_eq_add,smul_add]

theorem bar_interior (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I)
    (hv : ∀ i, v i ∈ piece k I (e i)) :
    (dg₀ P).b (rawTensor P (n+1) v) =
      ∑ i : Fin n, koszulSign k (pre e i + e i.castSucc - 1) • rawTensor P n (collapse i v) := by
  induction n with
  | zero =>
    rw [rawTensor_next,b_step P (hv 0),rawTensor_empty,HigherReconstruction.Characteristic.DiagonalBar.left_one,
      (dg₀ P).b_zero,mul_zero,add_zero,smul_zero,Fintype.sum_empty]
  | succ n ih =>
    rw [rawTensor_next,b_step P (hv 0),ih (rest e) (rest v) (fun i => hv i.succ),
      Fin.sum_univ_succ,show pre e 0 = 0 by simp [pre],zero_add,
      show e (0:Fin (n+1)).castSucc = e 0 from rfl,collapse_head,
      rawTensor_cons,rawTensor_next P (rest v),left_apply,mul_basis,smul_add,
      Finset.mul_sum,Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pre_tail,collapse_tail,rawTensor_cons,mul_smul_comm,smul_smul,
      ← koszulSign_add,show e 0-1 + pre (rest e) i + e i.succ.castSucc - 1 =
        e 0-1+(pre (rest e) i + rest e i.castSucc - 1) by
          rw [show e i.succ.castSucc = rest e i.castSucc by rfl];ring]

#print axioms rawTensor_basis
#print axioms evaluate_bar
#print axioms theta_basis
#print axioms bar_interior
end HigherReconstruction.ContactFormal.HKR.CF.Array
end

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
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
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.BarAdjacent HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic (ArrayGraded)
open HigherReconstruction.OddRoof HigherReconstruction.ContactFormal
open scoped Classical
variable (P : Palette k I)

open HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.HHBarMap (ext_word)
open HigherReconstruction.OddRoof.Taylor (dg₀ coordMul_at)
open HigherReconstruction.OddRoof.Taylor.Twist (eps eps_word boundary eps_δ)

/-! Apply the two outer end faces with the θ correction on the
UNSUSPENDED degree, then insert the interior binary operations. -/

theorem at_left (d : ℤ) (f : ∀ n, Eval k I n)
    (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I) (hv : v 0 ∈ piece k I (e 0)) :
    conv (dg₀ P) ((θ (wt false P.g) d).comp corestrict) (eps (array P f))
      (rawTensor P (n+1) v) =
      koszulSign k (d*e 0) • P.basic.repr (v 0 * f n (letterTensor (rest v))) := by
  rw [rawTensor_next,conv_first,theta_basis P hv,evaluate_bar,map_smul,
    LinearMap.smul_apply,mul_basis]

theorem at_right (d : ℤ) (f : Large k I d)
    (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I) (hv : ∀ i, v i ∈ piece k I (e i)) :
    conv (dg₀ P) ((θ (wt false P.g) 1).comp (eps (array P (fun i => (f i).val)))) corestrict
      (rawTensor P (n+1) v) =
      koszulSign k (d+width (lead e)) •
        P.basic.repr ((f n).val (letterTensor (lead v)) * v (Fin.last n)) := by
  have h : (f n).val (letterTensor (lead v)) ∈ piece k I (d+width (lead e)) :=
    (f n).property (e:=lead e) (v:=lead v) (fun i => hv i.castSucc)
  rw [rawTensor_last,conv_last,LinearMap.comp_apply,evaluate_bar,theta_basis P h,one_mul,
    map_smul,LinearMap.smul_apply,mul_basis]

theorem boundary_at (d : ℤ) (f : Large k I d)
    (e : Fin (n+1) → ℤ) (v : Fin (n+1) → Exterior k I) (hv : ∀ i, v i ∈ piece k I (e i)) :
    boundary (dg₀ P) (d-1) (eps (array P (fun j => (f j).val))) (rawTensor P (n+1) v) =
      koszulSign k d • P.basic.repr (faceTest d (f n).val e v) := by
  rw [Taylor.Twist.boundary,at_right P d f e v hv,sub_add_cancel,at_left P d _ e v (hv 0),
    bar_interior P e v hv,faceTest,koszulSign_add d,show koszulSign k (d-1) = -koszulSign k d by
      rw [neg_sign,show d+1=d-1+2*1 by omega,sign_even]]
  simp only [kparity,map_add,map_sub,map_sum,map_smul,evaluate_bar,neg_smul,smul_add,
    smul_sub,sub_neg_eq_add,← smul_smul]
  abel

theorem empty_boundary (d : ℤ) (f : ∀ n, Eval k I n) :
    boundary (dg₀ P) (d-1) (eps (array P f)) 1 = 0 := by
  simp only [Taylor.Twist.boundary,conv_one,LinearMap.comp_apply,core_one,map_zero,
    LinearMap.zero_apply,(dg₀ P).b_zero,smul_zero,neg_zero,sub_zero]

theorem delta_eval (d : ℤ) (f : Large k I d)
    (w : Fin (n+1) → Atom P) :
    dAt P .even (d-1) (typed P d f).val (List.ofFn w) =
      koszulSign k d •
        P.basic.repr (faceTest d (f n).val (Taylor.internal P false ∘ w) (P.basic ∘ w)) := by
  let a := array P (fun j => (f j).val)
  change Taylor.δ (dg₀ P) (d-1) a (List.ofFn w) = _
  rw [← eps_word (Taylor.δ (dg₀ P) (d-1) a) (List.ofFn w),eps_δ (dg₀ P) (by rfl) (array_grade P d f),← rawTensor_basis P w]
  exact boundary_at P d f _ _ fun i => P.evenFrame.degree (w i)

theorem delta_empty (d : ℤ) (f : Large k I d) :
    dAt P .even (d-1) (typed P d f).val [] = 0 := by
  change Taylor.δ (dg₀ P) (d-1) (array P (fun j => (f j).val)) [] = _
  rw [← eps_word (Taylor.δ (dg₀ P) (d-1) (array P (fun j => (f j).val))) [],eps_δ (dg₀ P) (by rfl) (array_grade P d f),word_nil,empty_boundary]

#print axioms at_left
#print axioms at_right
#print axioms boundary_at
#print axioms delta_eval
#print axioms delta_empty
end HigherReconstruction.ContactFormal.HKR.CF.Array
end

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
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
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.BarAdjacent HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic (ArrayGraded)
open HigherReconstruction.OddRoof HigherReconstruction.ContactFormal
open scoped Classical
variable (P : Palette k I)

/-! Differential before weighting by the exterior masks.
The ordinary cochain degree is d and the shifted Lie degree is d−1.
The two differentials differ by a single minus. -/
abbrev Forms (k I : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I] (d : ℤ) :=
  (normalized (evenBar k I)).Co (regular (evenBar k I)) d

def letters (d : ℤ) : Forms k I d ≃ₗ[k] Taylor.evenC P (d-1) :=
  (readLarge (regular (evenBar k I)) d).trans (typed P d)

theorem letters_at {d : ℤ} (f : Forms k I d) (v : Fin n → Atom P) :
    (letters P d f).val (List.ofFn v) =
      P.basic.repr ((f n).val (outer 1 (letterTensor (P.basic ∘ v)) 1)) :=
  typed_eval P d (readLarge _ _ f) v

theorem face (d : ℤ) (f : Forms k I d) (e : Fin (n+1) → ℤ)
    (v : Fin (n+1) → Exterior k I) (h : ∀ i, v i ∈ piece k I (e i)) :
    (((ordinaryHH k I).d d f) (n+1)).val (outer 1 (letterTensor v) 1) =
      koszulSign k (d+1) • faceTest d (readLarge (regular (evenBar k I)) d f n).val e v := by
  change parity k (d+1) • (f n).val (delta (evenBar k I).sign n (term 1 v 1)) = _
  have u := readLarge_symm (readLarge (regular (evenBar k I)) d f) n
  rw [LinearEquiv.symm_apply_apply] at u
  rw [u,kparity]
  exact congrArg (fun y : Exterior k I => koszulSign k (d+1) • y)
    (faceTest_eq (evenBar k I) d (readLarge (regular (evenBar k I)) d f n).val (e:=e) (v:=v) h)

theorem letters_diff (d : ℤ) (f : Forms k I d) :
    (letters P (d+1) ((ordinaryHH k I).d d f)).val =
      -dAt P .even (d-1) (letters P d f).val := by
  funext u
  induction u using List.ofFnRec with
  | h n v =>
    let w := readLarge (regular (evenBar k I)) d f
    rw [letters_at,Pi.neg_apply]
    change _ = -dAt P .even (d-1) (typed P d w).val (List.ofFn v)
    cases n with
    | zero =>
      rw [List.ofFn_zero,delta_empty,neg_zero]
      exact map_zero _
    | succ n =>
      rw [delta_eval P d w v,face d f (Taylor.internal P false ∘ v) (P.basic ∘ v) (fun i => P.evenFrame.degree (v i)),
        map_smul,← neg_sign,neg_smul]

#print axioms letters
#print axioms face
#print axioms letters_diff
end HigherReconstruction.ContactFormal.HKR.CF.Array
end
