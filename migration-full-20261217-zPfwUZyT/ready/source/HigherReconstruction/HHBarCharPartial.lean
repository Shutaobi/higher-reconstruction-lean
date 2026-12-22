import HigherReconstruction.HHBarCharPerturb

/-!
# §2.4: differentiation in an omitted contraction

The partial derivative here is an actual operator on the exterior
algebra. Removing each contraction has the signed Leibniz formula;
in particular a cubic twist changes a coordinate by a nilpotent
quadratic correction, uniformly over the polynomial base.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.Point
open HigherReconstruction.CompletedDiagonalOperators

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (e : I → Module.Dual R V)

variable {W : Ops R V}

def partialOp (x : V) : Ops R V →ₗ[R] Ops R V := delta (wedge (R:=R) x)

theorem partial_single (x : V) (i : I) :
    partialOp x (contract (e i)) = scalar (e i x) := by
  rw [partialOp,delta_apply,parity_contract,negmul,sub_neg_eq_add,add_comm,basicCAR]

theorem partial_one (x : V) : partialOp x (1 : Ops R V) = 0 := by
  rw [partialOp,delta_apply,map_one,mul_one,one_mul,sub_self]

theorem partial_cons (x : V) (i : I) (w : List I) :
    partialOp x (mono e (i::w)) = (e i x) • mono e w - contract (e i) * partialOp x (mono e w) := by
  have s := partial_single e x i
  unfold partialOp at *
  rw [mono_cons,delta_mul,s,parity_contract,negmul,← sub_eq_add_neg,scalar,
    Algebra.smul_def]

theorem partial_mono (x : V) (w : List I) :
    partialOp x (mono e w) ∈ E e (w.length-1) := by
  induction w with
  | nil => rw [mono_nil,partial_one]; exact Submodule.zero_mem _
  | cons i w ih =>
    rw [List.length_cons,Nat.add_sub_cancel,partial_cons]
    apply Submodule.sub_mem _ (Submodule.smul_mem _ _ (mono_mem e w le_rfl))
    exact decrease e (show w.length ≤ 1+(w.length-1) by omega) (product e (mono_single e i) ih)

theorem partial_mem (x : V) {n : ℕ} (hw : W ∈ E e (n+1)) :
    partialOp x W ∈ E e n := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,hw,rfl⟩ := h
    exact decrease e (show n ≤ w.length-1 by omega) (partial_mono e x w)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

theorem partial_zero (x : V) (hx : ∀ i, e i x = 0) {n : ℕ} (hw : W ∈ E e n) :
    partialOp x W = 0 := by
  apply delta_E e _ hw
  intro i
  change partialOp x (contract (e i)) = 0
  rw [partial_single,hx,scalar,map_zero]

theorem partial_nil [Fintype I] (x : V) (hw : W ∈ E e 3) (t : R)
    (n : ℕ) (size : Fintype.card I < n*2) : (-(t • partialOp x W))^n = 0 := by
  apply nil e (m:=2) _ n size
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (partial_mem e x hw))

theorem coordinate (a : Module.Dual R V) (v x : V) (odd : parity W = -W) (t : R) :
    delta (factorization a v + t • W) (wedge x) =
      scalar (a x) + t • partialOp x W := by
  rw [← delta_wedge a v x,partialOp,delta_apply,delta_apply,delta_apply,parity_wedge,odd,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,negmul,negmul,negmul,
    smul_neg,sub_neg_eq_add,sub_neg_eq_add,smul_add]
  abel

theorem old_coordinate (a : Module.Dual R V) (v x : V) (hx : ∀ i, e i x = 0)
    {n : ℕ} (hw : W ∈ E e n) (odd : parity W = -W) (t : R) :
    delta (factorization a v + t • W) (wedge x) = scalar (a x) := by
  rw [coordinate a v x odd,partial_zero e x hx hw,smul_zero,add_zero]

#print axioms partial_cons
#print axioms partial_nil
#print axioms coordinate
#print axioms old_coordinate
end HigherReconstruction.Characteristic.Point
