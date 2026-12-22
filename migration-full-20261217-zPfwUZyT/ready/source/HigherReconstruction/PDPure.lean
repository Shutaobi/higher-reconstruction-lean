import HigherReconstruction.PDRectTopology

/-!
# The dense algebraic tensor and its canonical comparison

An ordinary tensor of arbitrary functionals is sent to the pairing
(x,y) ↦ f(x)g(y). Its image at every finite rectangle is precisely
the ordinary tensor of the quotient maps. No algebraic surjectivity
onto the completed tensor is asserted.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {I J : Type u}
open scoped Classical

def pairing (l : Dual k V) (m : Dual k W) : Dual k (V ⊗[k] W) :=
  (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map l m)

theorem pairing_apply (l : Dual k V) (m : Dual k W) (x : V) (y : W) :
    pairing l m (x ⊗ₜ[k] y) = l x * m y := by
  rw [pairing,LinearMap.comp_apply,TensorProduct.map_tmul];rfl

def inclusion : Dual k V ⊗[k] Dual k W →ₗ[k] Dual k (V ⊗[k] W) :=
  TensorProduct.lift (LinearMap.mk₂ k pairing
    (by intro a b c;apply TensorProduct.ext';intro x y
        simp only [pairing_apply,LinearMap.add_apply,add_mul])
    (by intro a b c;apply TensorProduct.ext';intro x y
        simp only [pairing_apply,LinearMap.smul_apply,smul_eq_mul,mul_assoc])
    (by intro a b c;apply TensorProduct.ext';intro x y
        simp only [pairing_apply,LinearMap.add_apply,mul_add])
    (by intro a b c;apply TensorProduct.ext';intro x y
        simp only [pairing_apply,LinearMap.smul_apply,smul_eq_mul,mul_left_comm]))

theorem inclusion_tmul (l : Dual k V) (m : Dual k W) :
    inclusion (l ⊗ₜ[k] m) = pairing l m := rfl

namespace Rect
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable (b : Module.Basis I k V) (c : Module.Basis J k W)

theorem quotient_tensor (a : Pair I J) (z : Dual k V ⊗[k] Dual k W) :
    restrict b c a (inclusion z) = TensorProduct.map (cut b a.1) (cut c a.2) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul l m =>
    apply (chart k a).injective
    funext i j
    rw [restrict_apply,inclusion_tmul,pairing_apply,TensorProduct.map_tmul,
      chart_pure,cut_apply,cut_apply]

theorem compare_inclusion (a : Pair I J) (z : Dual k V ⊗[k] Dual k W) :
    (compare b c (inclusion z)).val a = TensorProduct.map (cut b a.1) (cut c a.2) z :=
  quotient_tensor b c a z

theorem approx (l : Dual k (V ⊗[k] W)) (a : Pair I J) :
    ∃ z : Dual k V ⊗[k] Dual k W, restrict b c a (inclusion z) = restrict b c a l := by
  obtain ⟨z,hz⟩ := TensorProduct.map_surjective (cut_onto b a.1) (cut_onto c a.2)
    (restrict b c a l)
  exact ⟨z, (quotient_tensor b c a z).trans hz⟩

theorem dense (U : Set (Dual k (V ⊗[k] W))) (h : @IsOpen _ (weak k (V ⊗[k] W)) U)
    (l : Dual k (V ⊗[k] W)) (hl : l ∈ U) :
    ∃ z : Dual k V ⊗[k] Dual k W, inclusion z ∈ U := by
  let bv := Module.Free.chooseBasis k V
  let cw := Module.Free.chooseBasis k W
  obtain ⟨s,hs⟩ := (weak_iff (bv.tensorProduct cw) U).mp h l hl
  obtain ⟨z,hz⟩ := approx bv cw l (s.image Prod.fst,s.image Prod.snd)
  exact ⟨z, hs _ (finite_control bv cw s _ _ hz)⟩

#print axioms compare_inclusion
#print axioms dense
end Rect
end HigherReconstruction.PCDual

