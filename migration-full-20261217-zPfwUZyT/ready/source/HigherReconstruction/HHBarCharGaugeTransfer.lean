import HigherReconstruction.HHBarCharGaugeRead

/-!
The finite Leibniz operator descends on the literal quotient, and
agrees there with interior insertion. This uses the ordered insertion
homotopy, not a cup or HKR axiom.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Gauge
variable {D : RawDG k g} {x y : L k A} {s : ℤ}
set_option maxHeartbeats 800000

open Ordered (insert exacts insert_add insert_zero)
variable {F H : Op k A} {P Q : Module.End k (Co k A)}


structure Transfers (D : RawDG k g) (x : L k A) (H : Op k A)
    (p : ℤ) (P : Module.End k (Co k A)) : Prop where
  eval : ∀ (f : Co k A) (v : V k A), v ∈ AtLeast k A 2 →
    evaluate D (p+1) f (H v) = evaluate D (p+1) (P f) v
  stable : ∀ {f : Co k A}, f ∈ exacts D p → P f ∈ exacts D p
  compare : ∀ z : D.bar.cycles p, P (symbol z) - insert g 0 x (symbol z) ∈ exacts D p

theorem response_formula (D : RawDG k g) (p : ℤ) (x y : L k A) (f : Co k A) :
    response D p x y f = (D.mul y).comp (insert g 0 x f) -
      koszulSign k (p+1) • (D.mul x).comp (insert g (-1) y f) := rfl

theorem transfers_two (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g (-1) y ∈ D.bar.cycles (-1))
    (p : ℤ) : Transfers D (D.mul x y) (two D x y) p (response D p x y) := by
  refine ⟨response_eval hx hy p,?_,?_⟩
  · intro f hf
    rw [response_formula]
    apply Submodule.sub_mem
    · have e := Ordered.shifted_exact hy (Ordered.insert_exact hx hf)
      rwa [neg_add_cancel,zero_add,add_zero] at e
    · apply Submodule.smul_mem
      have e := Ordered.shifted_exact hx (Ordered.insert_exact hy hf)
      rwa [show (0:ℤ)+1+(p+(-1))=p by omega] at e
  · intro z
    have e := Ordered.homotopy_exact hx hy z
    have j : koszulSign k ((p+1)*(-1)) = koszulSign k (p+1) := by
      rw [mul_neg_one]
      unfold koszulSign
      split <;> split <;> first | rfl | omega
    rw [neg_add_cancel,j,show p+(-1)+1=p by omega] at e
    have a := Submodule.neg_mem _ (Submodule.smul_mem _ (koszulSign k (p+1)) e)
    rw [smul_sub,smul_add,smul_smul,smul_smul,sign_square,one_smul,one_smul] at a
    rw [response_formula]
    convert a using 1
    abel

theorem eval_zero (D : RawDG k g) (n : ℤ) (w : V k A) (h : w ∈ AtLeast k A 2) :
    evaluate D n 0 w = 0 := by
  apply on_cells (P:=fun v => evaluate D n 0 v=0) w h
  · simp
  · intro u v a b;rw [map_add,a,b,zero_add]
  · intro a v e;rw [map_smul,e,smul_zero]
  · intro a v b; simp [eval_cell]

theorem eval_add (D : RawDG k g) (n : ℤ) (f f' : Co k A) (w : V k A) (h : w ∈ AtLeast k A 2) :
    evaluate D n (f+f') w = evaluate D n f w + evaluate D n f' w := by
  apply on_cells (P:=fun v => evaluate D n (f+f') v = evaluate D n f v + evaluate D n f' v) w h
  · simp
  · intro u v a b;rw [map_add,a,b,map_add,map_add,add_add_add_comm]
  · intro a v e;rw [map_smul,e,smul_add,map_smul,map_smul]
  · intro a v b; simp only [eval_cell,LinearMap.add_apply,map_add]

theorem Transfers.zero (D : RawDG k g) (p : ℤ) : Transfers D 0 0 p 0 where
  eval f v h := by rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero,eval_zero _ _ _ h]
  stable _ := Submodule.zero_mem _
  compare z := by rw [insert_zero,LinearMap.zero_apply,sub_zero];exact Submodule.zero_mem _

theorem Transfers.add (a : Transfers D x F p P) (b : Transfers D y H p Q) :
    Transfers D (x+y) (F+H) p (P+Q) where
  eval f v h := by rw [LinearMap.add_apply,LinearMap.add_apply,map_add,
    a.eval _ _ h,b.eval _ _ h,eval_add _ _ _ _ _ h]
  stable h := Submodule.add_mem _ (a.stable h) (b.stable h)
  compare z := by
    rw [LinearMap.add_apply,insert_add,← sub_add_sub_comm]
    exact Submodule.add_mem _ (a.compare z) (b.compare z)

#print axioms transfers_two
#print axioms Transfers.add
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
