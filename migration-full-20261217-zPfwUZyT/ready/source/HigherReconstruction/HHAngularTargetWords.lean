import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.Curry
import HigherReconstruction.HHAngularAxisSection
import HigherReconstruction.OddRoofTails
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

/-! A literal isomorphism from normalized word maps to arrays
annihilating the distinguished unit. Includes arity zero throughout. -/

abbrev Atom (P : Palette k I) := P.S × ℤ
abbrev Eval (k I : Type) [Field k] [DecidableEq I] (n : ℕ) :=
  Word k (Exterior k I) n →ₗ[k] Exterior k I

def evalML (f : Eval k I n) :
    MultilinearMap k (fun _ : Fin n => Exterior k I) (Exterior k I) :=
  f.compMultilinearMap ((PiTensorProduct.tprod k).compLinearMap (fun _ => NormalizedBar.norm))

theorem evalML_apply (f : Eval k I n) (v : Fin n → Exterior k I) :
    evalML f v = f (letterTensor v) := rfl

theorem eval_ext {f g : Eval k I n} (h : ∀ v : Fin n → Atom P,
    f (letterTensor (P.basic ∘ v)) = g (letterTensor (P.basic ∘ v))) : f = g := by
  have H : evalML f = evalML g :=
    Module.Basis.ext_multilinear (fun _ => P.basic) h
  exact lin_ext (fun v => DFunLike.congr_fun H v)

def eraseUnit : Module.End k (Exterior k I) :=
  P.basic.constr k (fun x => if x = (P.u,0) then 0 else P.basic x)

theorem basic_unit : P.basic (P.u,0) = 1 := P.evenFrame.one

theorem erase_basis (x : Atom P) :
    eraseUnit P (P.basic x) = if x = (P.u,0) then 0 else P.basic x :=
  P.basic.constr_basis k _ _

def liftUnit : Aug k (Exterior k I) →ₗ[k] Exterior k I :=
  (scalars k (Exterior k I)).liftQ (eraseUnit P) (by
    apply Submodule.span_le.mpr
    intro x hx
    change eraseUnit P x = 0
    rw [Set.mem_singleton_iff.mp hx,← basic_unit P,erase_basis,if_pos rfl])

theorem lift_basis (x : Atom P) :
    liftUnit P (NormalizedBar.norm (P.basic x)) = if x = (P.u,0) then 0 else P.basic x :=
  erase_basis P x

def free : ∀ n : ℕ, ((Fin n → Atom P) → Exterior k I) →
    MultilinearMap k (fun _ : Fin n => Exterior k I) (Exterior k I)
  | 0, f => MultilinearMap.constOfIsEmpty k _ (f Fin.elim0)
  | n+1, f => LinearMap.uncurryLeft (M:=fun _ : Fin (n+1) => Exterior k I)
      (P.basic.constr k (fun a => free n (fun v => f (Fin.cons a v))))

theorem free_basis (b : (Fin n → Atom P) → Exterior k I) (v : Fin n → Atom P) :
    free P n b (P.basic ∘ v) = b v := by
  induction n with
  | zero =>
    change b Fin.elim0 = b v
    exact congrArg b (Subsingleton.elim _ _)
  | succ n ih =>
    rw [free,LinearMap.uncurryLeft_apply,Function.comp_apply,P.basic.constr_basis]
    change free P n _ (P.basic ∘ Fin.tail v) = b v
    rw [ih,Fin.cons_self_tail]

def inverse (a : Arrays P) (n : ℕ) : Eval k I n :=
  PiTensorProduct.lift ((free P n (fun v => P.basic.repr.symm (a (List.ofFn v)))).compLinearMap
    (fun _ => liftUnit P))

theorem inverse_basis (a : Arrays P) (ha : Taylor.norm (P.u,0) a) (v : Fin n → Atom P) :
    inverse P a n (letterTensor (P.basic ∘ v)) = P.basic.repr.symm (a (List.ofFn v)) := by
  by_cases h : ∃ j, v j = (P.u,0)
  · obtain ⟨j,hj⟩ := h
    rw [unit_slot_zero _ j (by rw [Function.comp_apply,hj,basic_unit]),
      ha _ ((List.mem_ofFn' _ _).mpr ⟨j,hj⟩),map_zero,map_zero]
  push_neg at h
  have e : (fun i => liftUnit P (NormalizedBar.norm ((P.basic ∘ v) i))) = P.basic ∘ v := by
    funext i
    rw [Function.comp_apply,lift_basis,if_neg (h i)]
  rw [inverse,letterTensor,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,e,
    free_basis]

def array (f : ∀ n, Eval k I n) : Arrays P :=
  List.ofFnRec (C:=fun _ => Letters k (Atom P))
    (fun n v => P.basic.repr (f n (letterTensor (P.basic ∘ v))))

theorem array_ofFn (f : ∀ n, Eval k I n) (v : Fin n → Atom P) :
    array P f (List.ofFn v) = P.basic.repr (f n (letterTensor (P.basic ∘ v))) := by
  rw [array,List.ofFnRec_ofFn]

theorem array_norm (f : ∀ n, Eval k I n) : Taylor.norm (P.u,0) (array P f) := by
  intro w
  induction w using List.ofFnRec with
  | h n v =>
    intro h
    obtain ⟨j,hj⟩ := (List.mem_ofFn' _ _).mp h
    rw [array_ofFn,unit_slot_zero _ j (by rw [Function.comp_apply,hj,basic_unit]),map_zero,map_zero]

theorem array_inverse (a : Arrays P) (ha : Taylor.norm (P.u,0) a) :
    array P (inverse P a) = a := by
  funext w
  induction w using List.ofFnRec with
  | h n v =>
    rw [array_ofFn,inverse_basis P a ha,LinearEquiv.apply_symm_apply]

theorem inverse_array (f : ∀ n, Eval k I n) :
    inverse P (array P f) = f := by
  funext n
  apply eval_ext P
  intro v
  rw [inverse_basis P _ (array_norm P f),array_ofFn,LinearEquiv.symm_apply_apply]

def arrayL : (∀ n, Eval k I n) →ₗ[k] Arrays P where
  toFun := array P
  map_add' f g := by
    funext w
    induction w using List.ofFnRec with
    | h n v => rw [Pi.add_apply,array_ofFn,array_ofFn,array_ofFn,Pi.add_apply,
        LinearMap.add_apply,map_add]
  map_smul' a f := by
    funext w
    induction w using List.ofFnRec with
    | h n v => rw [Pi.smul_apply,array_ofFn,array_ofFn,Pi.smul_apply,LinearMap.smul_apply,map_smul];rfl

#print axioms eval_ext
#print axioms free_basis
#print axioms inverse_basis
#print axioms array_inverse
#print axioms inverse_array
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

/-! Transfer of the unbounded integer grading, and (independently)
the exterior grading which need not detect the Laurent exponent. -/

abbrev Large (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (d : ℤ) :=
  WordArray (regular (evenBar k I)) d

theorem letters_mem (f : Eval k I n) (v : Fin n → Exterior k I) (S : Submodule k (Exterior k I))
    (h : ∀ w : Fin n → Atom P, (∀ i, w i ∈ (P.basic.repr (v i)).support) →
      f (letterTensor (P.basic ∘ w)) ∈ S) :
    f (letterTensor v) ∈ S := by
  let A := fun i => (P.basic.repr (v i)).support
  let g := fun i j => (P.basic.repr (v i)) j • P.basic j
  have e : (fun i => ∑ j ∈ A i, g i j) = v := by
    funext i
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,A,g] using
      P.basic.linearCombination_repr (v i)
  change evalML f v ∈ S
  rw [← e,MultilinearMap.map_sum_finset]
  apply Submodule.sum_mem
  intro w hw
  let c : Fin n → k := fun i => P.basic.repr (v i) (w i)
  change evalML f (fun i => c i • P.basic (w i)) ∈ S
  rw [MultilinearMap.map_smul_univ]
  exact S.smul_mem _ (h w (Fintype.mem_piFinset.mp hw))

theorem argument_mem (a : Letters k (Atom P)) (S : Submodule k (Exterior k I))
    (h : ∀ x ∈ a.support, P.basic x ∈ S) : P.basic.repr.symm a ∈ S := by
  rw [Module.Basis.repr_symm_apply,Finsupp.linearCombination_apply,Finsupp.sum]
  exact S.sum_mem (fun x hx => S.smul_mem _ (h x hx))

theorem width_ofFn (v : Fin n → Atom P) :
    width (Taylor.internal P false ∘ v) = degree (wt false P.g) (List.ofFn v) := by
  simp only [degree,List.map_ofFn,List.sum_ofFn,width,Function.comp_apply,Taylor.internal,
    add_sub_cancel_right,Function.comp_def]

theorem exterior_ofFn (v : Fin n → Atom P) :
    degree (Taylor.exterior P) (List.ofFn v) = ∑ i,(P.size (v i).1:ℤ) := by
  simp only [degree,List.map_ofFn,List.sum_ofFn,Function.comp_def,Taylor.exterior]

theorem array_grade (d : ℤ) (f : Large k I d) :
    ArrayGraded (wt false P.g) (d-1) (array P (fun n => (f n).val)) := by
  intro w
  induction w using List.ofFnRec with
  | h n v =>
    intro x hx
    rw [array_ofFn] at hx
    have u : (f n).val (letterTensor (P.basic ∘ v)) ∈
        piece k I (d+width (Taylor.internal P false ∘ v)) :=
      (f n).property (e:=Taylor.internal P false ∘ v)
        (v:=P.basic ∘ v) (fun i => P.evenFrame.degree (v i))
    rw [width_ofFn] at u
    have z : wt false P.g x + 1 = d+degree (wt false P.g) (List.ofFn v) :=
      P.evenFrame.support u x hx
    omega

theorem inverse_grade (d : ℤ) (a : Arrays P) (h : a ∈ Taylor.evenC P (d-1)) :
    inverse P a n ∈ wordFunction (regular (evenBar k I)) n d := by
  intro e v hv
  refine letters_mem P (inverse P a n) v (piece k I (d+width e)) (fun w hw => ?_)
  rw [inverse_basis P a h.1]
  have E : Taylor.internal P false ∘ w = e :=
    funext (fun i => P.evenFrame.support (hv i) (w i) (hw i))
  rw [← E,width_ofFn]
  apply argument_mem
  intro x hx
  have m := h.2 _ x hx
  rw [show d + degree (wt false P.g) (List.ofFn w) = wt false P.g x + 1 by omega]
  exact P.evenFrame.degree x

def typed (d : ℤ) : Large k I d ≃ₗ[k] Taylor.evenC P (d-1) where
  toFun f := ⟨array P (fun n => (f n).val),array_norm P _,array_grade P d f⟩
  invFun a n := ⟨inverse P a.val n,inverse_grade P d _ a.property⟩
  left_inv f := by
    funext n
    exact Subtype.ext (congrFun (inverse_array P (fun n => (f n).val)) n)
  right_inv a := Subtype.ext (array_inverse P a.val a.property.1)
  map_add' f g := Subtype.ext (map_add (arrayL P) (fun n => (f n).val) (fun n => (g n).val))
  map_smul' t f := Subtype.ext (map_smul (arrayL P) t (fun n => (f n).val))

theorem typed_eval (d : ℤ) (f : Large k I d) (v : Fin n → Atom P) :
    (typed P d f).val (List.ofFn v) =
      P.basic.repr ((f n).val (letterTensor (P.basic ∘ v))) :=
  array_ofFn P (fun i => (f i).val) v

theorem typed_inv (d : ℤ) (a : Taylor.evenC P (d-1)) (v : Fin n → Atom P) :
    ((typed P d).symm a n).val (letterTensor (P.basic ∘ v)) =
      P.basic.repr.symm (a.val (List.ofFn v)) :=
  inverse_basis P _ a.property.1 _

theorem coord_exterior {α : ℤ} {x : Exterior k I} (h : x ∈ part k I α)
    (z : Atom P) (hz : z ∈ (P.basic.repr x).support) : (P.size z.1:ℤ) = α := by
  unfold part at h
  split at h
  · rw [basic_exterior P h z hz,Int.toNat_of_nonneg (by assumption)]
  · rw [Submodule.mem_bot] at h
    simp [h] at hz

def Shift (d : ℤ) (f : Large k I d) (α : ℤ) : Prop :=
  ∀ n (e : Fin n → ℕ) (v : Fin n → Exterior k I), (∀ i, v i ∈ exactX k I (e i)) →
    (f n).val (letterTensor v) ∈ part k I (α + ∑ i,(e i:ℤ))

def Slice (a : Arrays P) (α : ℤ) : Prop :=
  ∀ w, ∀ z ∈ (a w).support, Taylor.changeExt P w z = α

theorem change_iff (d : ℤ) (f : Large k I d) (α : ℤ) :
    Shift d f α ↔ Slice P (typed P d f).val α := by
  constructor
  · intro h w
    induction w using List.ofFnRec with
    | h n v =>
      intro z hz
      rw [typed_eval] at hz
      have H := coord_exterior P
        (h n (fun i => P.size (v i).1) (P.basic ∘ v) (fun i => P.evenFrame.order (v i))) z hz
      rw [Taylor.changeExt,Taylor.exterior,exterior_ofFn,H,add_sub_cancel_right]
  · intro h m e v hv
    refine letters_mem P (f m).val v _ (fun w hw => ?_)
    rw [← LinearEquiv.symm_apply_apply P.basic.repr ((f m).val _),← typed_eval]
    apply argument_mem
    intro z hz
    have H := h _ z hz
    rw [Taylor.changeExt,Taylor.exterior,exterior_ofFn] at H
    have r (i : Fin m) : P.size (w i).1 = e i := basic_exterior P (hv i) _ (hw i)
    simp only [r] at H
    rw [show α + ∑ i, (e i:ℤ) = (P.size z.1:ℤ) by omega,part_nat]
    exact P.evenFrame.order z

#print axioms letters_mem
#print axioms inverse_grade
#print axioms typed
#print axioms change_iff
end HigherReconstruction.ContactFormal.HKR.CF.Array
end
