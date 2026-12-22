import HigherReconstruction.HRFormsLine
import HigherReconstruction.HRFormsTag
import HigherReconstruction.HRFormsPointZero
import HigherReconstruction.HRFormsHorizons

/- HRFormsLinePieces | source 109c559193cb42ad5380b3c1078c0b0812b7a5d76da295661d4c26e6a3e94426
The Ω₁ homogeneous pieces are exactly k[t₀], k[t₀]dt₀ and zero otherwise. The chosen odd-coordinate parametrization uses −y dt₀, because Shift.Forms.move_dt has sign −1. This fixes the sign of the interval evolution before any MC theorem. -/

/-! The two actual coefficient spaces on a line. The odd coefficient
used here is -y dt₀, in agreement with Shift.Forms.move_dt.
This is the reason the interval evolution reads x' = d y + [x,y]. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open Polynomial TrivSqZeroExt
variable {k : Type} [Field k] [CharZero k]
set_option maxHeartbeats 600000

omit [CharZero k] in
theorem differential_hom (p : Polynomial k) : Hom 1 (differential k p) :=
  Hom.times (poly_hom p) (Hom.form 0)

theorem split (a : Forms k 1) :
    a = poly k (read k a).fst + differential k (read k a).snd := by
  rw [← write_inl,← write_inr,← map_add,inl_fst_add_inr_snd_eq]
  exact (DFunLike.congr_fun (write_read k) a).symm

theorem project {e : ℤ} {a : Forms k 1} (ha : Hom e a) :
    a = (if 0=e then poly k (read k a).fst else 0) +
      (if 1=e then differential k (read k a).snd else 0) := by
  have t := congrArg (projGrade k 1 e) (split a)
  rwa [ha.proj,if_pos rfl,map_add,(poly_hom _).proj,(differential_hom _).proj] at t

theorem read_even (a : piece k 1 0) : poly k (read k a.val).fst = a.val := by
  simpa using (project (show Hom 0 a.val from a.property)).symm

theorem read_odd (a : piece k 1 1) : differential k (read k a.val).snd = a.val := by
  simpa using (project (show Hom 1 a.val from a.property)).symm

theorem read_above {e : ℤ} (he : 1<e) (a : piece k 1 e) : a = 0 := by
  apply Subtype.ext
  simpa only [if_neg (show (0:ℤ) ≠ e by omega),if_neg (show (1:ℤ) ≠ e by omega),zero_add]
    using project (show Hom e a.val from a.property)

def even (k : Type) [Field k] [CharZero k] : Polynomial k ≃ₗ[k] ↥(piece k 1 0) where
  toFun p := ⟨poly k p,poly_hom p⟩
  map_add' p q := Subtype.ext (map_add (poly k) p q)
  map_smul' c p := Subtype.ext (map_smul (poly k).toLinearMap c p)
  invFun a := (read k a.val).fst
  left_inv p := by change (read k (poly k p)).fst = p; rw [read_poly]; rfl
  right_inv a := Subtype.ext (read_even a)

def odd (k : Type) [Field k] [CharZero k] : Polynomial k ≃ₗ[k] ↥(piece k 1 1) where
  toFun p := ⟨-(differential k p),(piece k 1 1).neg_mem (differential_hom p)⟩
  map_add' p q := by
    apply Subtype.ext
    change -differential k (p+q) = -(differential k p) + -(differential k q)
    rw [map_add,neg_add]
  map_smul' c p := by
    apply Subtype.ext
    change -differential k (c • p) = c • -(differential k p)
    rw [map_smul,smul_neg]
  invFun a := -(read k a.val).snd
  left_inv p := by
    change -(read k (-differential k p)).snd = p
    rw [map_neg,read_differential,snd_neg,snd_inr,neg_neg]
  right_inv a := by
    apply Subtype.ext
    change -(differential k (-(read k a.val).snd)) = a.val
    rw [map_neg,neg_neg,read_odd]

theorem even_apply (p : Polynomial k) : (even k p).val = poly k p := rfl
theorem odd_apply (p : Polynomial k) : (odd k p).val = - differential k p := rfl

#print axioms read_above
#print axioms even
#print axioms odd
end HigherReconstruction.HRForms.Line
end

/- HRFormsLineCarrier | source e3ae892788ae0e7341b4625a0888f89654cb65920573cd8f87f547ee09a9c435
On the same graded completed tower used by curvature at all simplicial degrees, the one-simplex underlying degree-zero carrier is exactly a pair of compatible polynomial coefficient families with the Shift.Forms sign. This is the carrier equivalence; the interval equation is separate. -/

/-! The completed degree-zero carrier on the interval is exactly the pair
of compatible polynomial coefficient towers. The old dt coefficient is the
negative of the odd coefficient; this is built into Line.odd. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k]
set_option maxHeartbeats 1600000

namespace Ops
variable (A : Ops k)

abbrev Wires := (A.D 1).Limit (Polynomial k) × (A.D 0).Limit (Polynomial k)

def line : A.Wires ≃ A.Zero 1 where
  toFun z := fun
    | 0 => (A.D 1).changeEquiv (Line.even k) z.1
    | 1 => (A.D 0).changeEquiv (Line.odd k) z.2
    | _+2 => 0
  invFun x := (((A.D 1).changeEquiv (Line.even k)).symm (x 0),
    ((A.D 0).changeEquiv (Line.odd k)).symm (x 1))
  left_inv z := by
    apply Prod.ext
    · exact Equiv.symm_apply_apply ((A.D 1).changeEquiv (Line.even k)) z.1
    · exact Equiv.symm_apply_apply ((A.D 0).changeEquiv (Line.odd k)) z.2
  right_inv x := by
    funext a
    match a with
    | 0 => exact Equiv.apply_symm_apply _ _
    | 1 => exact Equiv.apply_symm_apply _ _
    | j+2 => exact (A.high_slot x (j+2) (by omega)).symm

theorem line_even (z : A.Wires) (m : ℕ) :
    (A.line z 0).val m = (Line.even k).toLinearMap.lTensor ((A.D 1).G m) (z.1.val m) := rfl

theorem line_odd (z : A.Wires) (m : ℕ) :
    (A.line z 1).val m = (Line.odd k).toLinearMap.lTensor ((A.D 0).G m) (z.2.val m) := rfl

theorem line_other (x : A.Zero 1) (f : ℕ) (hf : 1<f) : x f = 0 :=
  A.high_slot x f hf

#print axioms line
#print axioms line_even
#print axioms line_odd
#print axioms line_other
end Ops
end HigherReconstruction.HRForms
end

/- HRFormsLineHigh | source 368b6b423c201e3eb4af26db3488be614b2b3c1b3db88ede77bb05081bfa0f7c
All exterior-degree curvature rows ≥ 2 vanish on the completed line. The MC criterion on Ω₁ reduces exactly to the two residual equations at f = 0 and f = 1. -/

/-! The two interval residual equations are enough: every higher
curvature row vanishes by its exterior degree on Ω₁. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k]
set_option maxHeartbeats 550000

namespace Ops
variable (A : Ops k)

/-- No second proof of the high-degree bound is needed for the interval. -/
theorem curv_off_line (x : A.Zero 1) (f : ℕ) (hf : 1<f) :
    A.curv x f = 0 :=
  A.curv_high x f hf

theorem line_iff (x : A.Zero 1) : A.MC x ↔ A.curv x 0 = 0 ∧ A.curv x 1 = 0 := by
  refine ⟨fun h => ⟨h 0,h 1⟩,?_⟩
  intro h f
  match f with
  | 0 => exact h.1
  | 1 => exact h.2
  | b+2 => exact A.curv_off_line x _ (by omega)

#print axioms curv_off_line
#print axioms line_iff
end Ops
end HigherReconstruction.HRForms
end
