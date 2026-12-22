import HigherReconstruction.HHBarCharPrism

/-!
The explicit prism boundary identifies every coefficient at the
twisted point with a divided adjoint on the actual suspended Hochschild
cohomology quotient. It holds for **every** relative extension.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}

variable {W : Odd D} (z : Relative W p) (E : StrictUnit D)


variable [CharZero k] {x : D.bar.HH p}

def pieceAt (r n : ℕ) : D.bar.pointCycles p :=
  (-1:k)^n • D.bar.empty p (D.bar.divided W.cycle (z.restriction false r) n)

theorem pieceAt_val (r n : ℕ) :
    (pieceAt z r n).val = letter (sourceTerm z r n) := by
  have e : (-letter W.x)^n = (-1:k)^n • (letter W.x)^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul,pow_zero]
    | succ n h => rw [pow_succ,h,pow_succ,pow_succ,mul_neg,smul_mul_assoc,
        mul_smul,neg_one_smul,smul_neg]
  change (-1:k)^n • (D.bar.empty p (D.bar.divided W.cycle _ n)).val = _
  rw [D.bar.divided_empty (x:=W.x) (w:=W.cycle) rfl,sourceTerm_apply,e,map_smul,map_smul,
    map_smul,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  rfl

theorem altPoint_val (r n : ℕ) :
    (alt (pieceAt z) r n).val = letter (alt (sourceTerm z) r n) := by
  induction r generalizing n with
  | zero => exact pieceAt_val z _ _
  | succ r h =>
    rw [alt,alt,map_sub]
    exact congrArg₂ (· - ·) (pieceAt_val z _ _) (h _)

include E in
theorem prism_class (r : ℕ) :
    D.bar.point p (alt (pieceAt z) r 0) = output z true r := by
  rw [output,AlgebraBar.chi_mk,AlgebraBar.point_eq]
  refine ⟨(-koszulSign k (p+1)) • letter (alt (primitive z E) r 0),
    Submodule.smul_mem _ _ ⟨alt_grade z E r 0,_,rfl⟩,?_⟩
  change D.b _ = (alt (pieceAt z) r 0).val - (D.bar.empty p (z.restriction true r)).val
  rw [altPoint_val,prism_boundary]

def dividedValue (W : Odd D) (x : D.bar.HH p) (n : ℕ) : D.bar.H p :=
  D.bar.chi p ((n.factorial:k)⁻¹ • (⇑(D.bar.ad W.cycle p))^[n] x)

omit [CharZero k] in
theorem divided_zero (W : Odd D) (n : ℕ) : dividedValue (p:=p) W 0 n = 0 := by
  have e : (⇑(D.bar.ad W.cycle p))^[n] 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
  rw [dividedValue,e,smul_zero,map_zero]

omit [CharZero k] in
theorem piecePoint (ext : Extends z x) (r n : ℕ) :
    D.bar.point p (pieceAt z r n) =
      (-1:k)^n • dividedValue W (if r = 0 then x else 0) n := by
  rw [pieceAt,map_smul,← AlgebraBar.chi_mk,AlgebraBar.divided_mk,ext]
  rfl

omit [CharZero k] in
theorem altPoint (ext : Extends z x) (r n : ℕ) :
    D.bar.point p (alt (pieceAt z) r n) = (-1:k)^n • dividedValue W x (n+r) := by
  induction r generalizing n with
  | zero => rw [alt,piecePoint z ext,if_pos rfl,Nat.add_zero]
  | succ r h =>
    rw [alt,map_sub,piecePoint z ext,if_neg (Nat.succ_ne_zero r),divided_zero,smul_zero,
      zero_sub,h,pow_succ,mul_smul,neg_one_smul,smul_neg,neg_neg,
      show n+1+r=n+(r+1) by omega]

include E in
theorem coefficient (ext : Extends z x) (r : ℕ) :
    output z true r =
      D.bar.chi p ((r.factorial:k)⁻¹ • (⇑(D.bar.ad W.cycle p))^[r] x) := by
  rw [← prism_class z E,altPoint z ext,pow_zero,one_smul,Nat.zero_add]
  rfl

#print axioms prism_class
#print axioms coefficient
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
