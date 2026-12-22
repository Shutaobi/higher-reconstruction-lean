import HigherReconstruction.OddRoofDRSelected
import HigherReconstruction.OddRoofSymKinetic
import Mathlib.LinearAlgebra.PiTensorProduct

/-! Actual multihomogeneous tensor components for the shifted weighted
Taylor comparison. The base map is the literal Series.eval, not a
chosen multilinear extension on a model. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1000000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

namespace Stage
namespace Shift
namespace Homogeneous

variable {n : ℕ}
private theorem ofFn_edit {B : Type*} {D : Fin n → Type*}
    (f : ∀ i, D i → B) (x : ∀ i, D i) (i : Fin n) (y : D i) :
    List.ofFn (fun j => f j (Function.update x i y j)) =
      (List.ofFn (fun j => f j (x j))).take i.val ++
      f i y :: (List.ofFn (fun j => f j (x j))).drop (i.val+1) := by
  have e : List.ofFn (fun j => f j (Function.update x i y j)) =
      (List.ofFn (fun j => f j (x j))).set i.val (f i y) := by
    apply List.ext_getElem?
    intro j
    by_cases h : j < n
    · by_cases q : i.val = j
      · subst j
        simp [i.isLt]
      · have ne : (⟨j,h⟩ : Fin n) ≠ i := fun z => q ((congrArg Fin.val z).symm)
        simp [h,q,Function.update_of_ne ne]
    · simp [h]
  simpa [List.set_eq_take_append_cons_drop,i.isLt] using e

abbrev Piece (k I : Type) [Field k] [DecidableEq I] (W : ℕ)
    (degree rate : Fin n → ℤ) (i : Fin n) :=
  ↥(Weight.space k I W (degree i + 1) (rate i))

variable (T : Series P W) (degree rate : Fin n → ℤ)
    (hr : ∀ i, 1 ≤ rate i)

def words (x : ∀ i, Piece k I W degree rate i) : Word k I :=
  List.ofFn (fun i => (degree i,(x i).val))

omit [CharZero k] [Fintype I] in
theorem words_update (x : ∀ i, Piece k I W degree rate i) (i : Fin n)
    (y : Piece k I W degree rate i) :
    words degree rate (Function.update x i y) =
      (words degree rate x).take i.val ++ (degree i,y.val) ::
        (words degree rate x).drop (i.val+1) :=
  ofFn_edit (fun j (v : Piece k I W degree rate j) => (degree j,v.val)) x i y

include hr in
omit [CharZero k] in
theorem local_slot (x : ∀ i, Piece k I W degree rate i) (i : Fin n) :
    ∃ f : Piece k I W degree rate i →ₗ[k] Arrays P,
      ∀ y, f y = eval T (words degree rate (Function.update x i y)) := by
  obtain ⟨f,hf⟩ := slot T ((words degree rate x).take i.val)
    ((words degree rate x).drop (i.val+1)) (degree i)
  let e : Piece k I W degree rate i →ₗ[k] Weight.Pos k I W (degree i+1) :=
    Submodule.inclusion (Weight.space_mono (hr i))
  exact ⟨f.comp e,fun y => (hf (e y)).trans (congrArg (eval T) (words_update degree rate x i y).symm)⟩

omit [CharZero k] in
def multilinear : MultilinearMap k (Piece k I W degree rate) (Arrays P) where
  toFun x := eval T (words degree rate x)
  map_update_add' := by
    intro e x i y z
    have he : e = instDecidableEqFin n := Subsingleton.elim _ _
    subst e
    obtain ⟨f,hf⟩ := local_slot T degree rate hr x i
    simpa only [hf] using f.map_add y z
  map_update_smul' := by
    intro e x i c y
    have he : e = instDecidableEqFin n := Subsingleton.elim _ _
    subst e
    obtain ⟨f,hf⟩ := local_slot T degree rate hr x i
    simpa only [hf] using f.map_smul c y

omit [CharZero k] in
def bounded : MultilinearMap k (Piece k I W degree rate)
    (tail P .even (W:ℤ) (∑ i, rate i) ((∑ i, degree i)+1)) :=
  (multilinear T degree rate hr).codRestrict _ (fun x =>
    filtered T (fun i => (degree i,(x i).val)) rate hr (fun i => (x i).property))

omit [CharZero k] in
def tensor : (⨂[k] i, Piece k I W degree rate i) →ₗ[k]
    (tail P .even (W:ℤ) (∑ i, rate i) ((∑ i, degree i)+1)) :=
  PiTensorProduct.lift (bounded T degree rate hr)

omit [CharZero k] in
theorem tensor_at (x : ∀ i, Piece k I W degree rate i) :
    (tensor T degree rate hr (PiTensorProduct.tprod k x)).val =
      eval T (words degree rate x) := by
  rw [tensor,PiTensorProduct.lift.tprod]
  rfl

open Grid.Sym Equiv

omit [CharZero k] in
theorem eval_swap {n : ℕ} (h : Swap T) (x : Fin n → Letter k I)
    (hx : ∀ i, (x i).2 ∈ Weight.Pos k I W ((x i).1+1))
    (a b : Fin n) (hab : b.val=a.val+1) :
    eval T (List.ofFn x) = Weight.χ k ((x a).1 * (x b).1) •
      eval T (List.ofFn (x ∘ swap a b)) := by
  obtain ⟨l,r,hl,hr⟩ := decode x a b hab
  rw [hl,hr]
  apply h l r (x a) (x b)
  rw [admissible,← hl]
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact hx i

omit [CharZero k] in
theorem eval_perm {n : ℕ} (h : Swap T) (π : Equiv.Perm (Fin n))
    (x : Fin n → Letter k I)
    (hx : ∀ i, (x i).2 ∈ Weight.Pos k I W ((x i).1+1)) :
    eval T (List.ofFn x) =
      Weight.χ k (inversions (fun i => (x i).1) π) • eval T (List.ofFn (x ∘ π)) := by
  revert x
  induction π using adjacent_induction with
  | base =>
    intro x _
    rw [inversions_id,show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul]
    rfl
  | step π a b hab ih =>
    intro x hx
    have e : (x ∘ swap a b) ∘ (swap a b * π) = x ∘ π := by
      funext i
      simp
    have y := ih (x ∘ swap a b) (fun i => hx _)
    rw [e] at y
    rw [eval_swap T h x hx a b hab,y,← mul_smul]
    exact congrArg (fun z : k => z • eval T (List.ofFn (x ∘ π)))
      (total_swap k (fun i => (x i).1) π a b hab).symm

omit [CharZero k] in
def tensorRead : (⨂[k] i, Piece k I W degree rate i) →ₗ[k] Arrays P :=
  Submodule.subtype _ ∘ₗ tensor T degree rate hr

omit [CharZero k] in
theorem tensorRead_at (x : ∀ i, Piece k I W degree rate i) :
    tensorRead T degree rate hr (PiTensorProduct.tprod k x) =
      eval T (words degree rate x) :=
  tensor_at T degree rate hr x

omit [CharZero k] in
theorem tensor_perm (h : Swap T) (π : Equiv.Perm (Fin n)) :
    tensorRead T degree rate hr =
      Weight.χ k (inversions degree π.symm) •
        ((tensorRead T (degree ∘ π.symm) (rate ∘ π.symm) (fun i => hr (π.symm i))).comp
          (PiTensorProduct.reindex k (Piece k I W degree rate) π).toLinearMap) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply,LinearMap.smul_apply,LinearMap.comp_apply]
  have e : ((PiTensorProduct.reindex k (Piece k I W degree rate) π).toLinearMap)
      (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (fun i => x (π.symm i)) :=
    PiTensorProduct.reindex_tprod π x
  let F := tensorRead T (degree ∘ π.symm) (rate ∘ π.symm) (fun i => hr (π.symm i))
  let sign : k := Weight.χ k (inversions degree π.symm)
  have h₀ : eval T (words degree rate x) =
      sign • eval T (words (degree ∘ π.symm) (rate ∘ π.symm) (fun i => x (π.symm i))) :=
    eval_perm T h π.symm (fun i => (degree i,(x i).val))
      (fun i => Weight.space_mono (hr i) (x i).property)
  have h₁ : F (PiTensorProduct.tprod k (fun i => x (π.symm i))) =
      eval T (words (degree ∘ π.symm) (rate ∘ π.symm) (fun i => x (π.symm i))) :=
    tensorRead_at T (degree ∘ π.symm) (rate ∘ π.symm) (fun i => hr (π.symm i)) _
  exact (tensorRead_at T degree rate hr x).trans
    (h₀.trans ((congrArg (fun a : Arrays P => sign • a) h₁.symm).trans
      (congrArg (fun z => sign • F z) e.symm)))

#print axioms eval_swap
#print axioms eval_perm
#print axioms tensorRead
#print axioms tensorRead_at
#print axioms tensor_perm

#print axioms words_update
#print axioms local_slot
#print axioms multilinear
#print axioms bounded
#print axioms tensor
#print axioms tensor_at
end Homogeneous
end Shift
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
