import HigherReconstruction.HRFormsTower

/-!
A filtration estimate survives scalar extension on *whole tensors*,
even if the given expression for an element has low terms canceling
between its summands. Work with the split projection onto each kernel.
-/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
set_option maxHeartbeats 750000
variable {k : Type} [Field k] {r b m n : ℕ}
variable {X Y U : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup U] [Module k U]

def strip (g : X →ₗ[k] Y) (s : Y →ₗ[k] X) := LinearMap.id - s.comp g

theorem strip_maps (g : X →ₗ[k] Y) (s : Y →ₗ[k] X) (hs : ∀ y, g (s y) = y) (x : X) :
    g (strip g s x) = 0 := by
  rw [strip,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub,hs,sub_self]

theorem strip_fixes (g : X →ₗ[k] Y) (s : Y →ₗ[k] X) (x : X ⊗[k] U) (hx : g.rTensor U x = 0) :
    (strip g s).rTensor U x = x := by
  rw [strip,LinearMap.rTensor_sub,LinearMap.sub_apply,LinearMap.rTensor_id_apply,
    LinearMap.rTensor_comp_apply,hx,map_zero,sub_zero]

#print axioms strip_maps

#print axioms strip_fixes

section
variable {V W : Fin r → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {B : Type} [AddCommGroup B] [Module k B]

/-- An annihilation test over the ground field suffices on the complete
tensor kernels, even when low weights cancel between pure terms. -/
theorem signed_kernel (p e : Fin r → ℤ) (F : MultilinearMap k V B)
    (g : ∀ i, V i →ₗ[k] W i) (s : ∀ i, W i →ₗ[k] V i) (hs : ∀ i y, g i (s i y) = y)
    (hn : ∀ v : ∀ i, V i, (∀ i, g i (v i) = 0) → F v = 0)
    (x : ∀ i, Mixed k V e n i)
    (hx : ∀ i, (g i).rTensor (piece k n (e i)) (x i) = 0) :
    signed p e F n x = 0 := by
  let J := fun i => strip (g i) (s i)
  have comm : ∀ v, (0 : Module.End k B) (F v) = F (fun i => J i (v i)) :=
    fun v => (hn (fun i => J i (v i)) (fun i => strip_maps (g i) (s i) (hs i) (v i))).symm
  have act : (fun i => (J i).rTensor (piece k n (e i)) (x i)) = x :=
    funext fun i => strip_fixes (k:=k) (X:=V i) (Y:=W i) (U:=↥(piece k n (e i))) (g i) (s i) (x i) (hx i)
  have vanish : (0 : Module.End k B).rTensor (Forms k n) (signed p e F n x) = 0 := by
    rw [LinearMap.rTensor_zero,LinearMap.zero_apply]
  exact (congrArg (signed p e F n) act.symm).trans
    ((signed_post p e F F J 0 comm x).symm.trans vanish)

#print axioms signed_kernel
end

namespace Row
variable (F : Row k r) (p e : Fin r → ℤ)

def SplitSource : Prop :=
  ∀ i a b (h : a ≤ b), ∃ s : (F.source i).G a →ₗ[k] (F.source i).G b,
    ∀ y, (F.source i).down a b h (s y) = y

def Filtered : Prop :=
  ∀ (b : ℕ) (a : Fin r → ℕ) (ha : ∀ i, a i ≤ b)
    (x : ∀ i, (F.source i).G b),
    (∀ i, (F.source i).down (a i) b (ha i) (x i) = 0) →
    b < ∑ i, (a i + 1) → F.raw b x = 0

theorem level_depth (hs : F.SplitSource) (hf : F.Filtered)
    (x : ∀ i, Mixed k (fun i => (F.source i).G b) e n i)
    (a : Fin r → ℕ) (ha : ∀ i, a i ≤ b)
    (hx : ∀ i, ((F.source i).down (a i) b (ha i)).rTensor (piece k n (e i)) (x i) = 0)
    (bound : b < ∑ i, (a i+1)) : F.level p e b n x = 0 :=
  signed_kernel (W:=fun i => (F.source i).G (a i)) p e (F.raw b)
    (fun i => (F.source i).down (a i) b (ha i))
    (fun i => (hs i (a i) b (ha i)).choose)
    (fun i => (hs i (a i) b (ha i)).choose_spec)
    (fun y hy => hf b a ha y hy bound) x hx

#print axioms level_depth

theorem complete_depth (hs : F.SplitSource) (hf : F.Filtered)
    (x : ∀ i, F.Inputs e n i) (a : Fin r → ℕ)
    (hx : ∀ i, (x i).val (a i) = 0) (bound : b < ∑ i, (a i + 1)) :
    (F.complete p e n x).val b = 0 := by
  rw [complete_at]
  by_cases hle : ∀ i, a i ≤ b
  · exact F.level_depth p e hs hf _ a hle
      (fun i => ((x i).property (a i) b (hle i)).trans (hx i)) bound
  push_neg at hle
  obtain ⟨i,hi⟩ := hle
  apply MultilinearMap.map_coord_zero _ i
  have he := (x i).property b (a i) hi.le
  rw [hx i,map_zero] at he
  exact he.symm

#print axioms complete_depth

theorem complete_high (hm : m<r) (hh : ∀ a < r, ∀ y, F.raw a y = 0) (x : ∀ i, F.Inputs e n i) :
    (F.complete p e n x).val m = 0 := by
  rw [complete_at,level,signed_zero p e (F.raw m) (hh m hm)]
  rfl

#print axioms complete_high
end Row
end HigherReconstruction.HRForms
end
