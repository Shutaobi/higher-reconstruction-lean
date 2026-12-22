import HigherReconstruction.ContactPolyvectorPath
import Mathlib.Algebra.Field.Power

/-! The odd Laurent extension's signs on a literal block insertion.
The pair at an entry is its (possibly suspended) exterior degree and
integer Laurent exponent. The output exponent shift 2c is even,
and δ is the actual (possibly suspended) insertion sign degree. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Clifford

abbrev Letter := ℤ × ℤ

def extDegree (x : List Letter) : ℤ := (x.map Prod.fst).sum
def exponent (x : List Letter) : ℤ := (x.map Prod.snd).sum

def crosses : List Letter → ℤ
  | [] => 0
  | x::xs => x.2 * extDegree xs + crosses xs

@[simp] theorem ext_append (x y : List Letter) :
    extDegree (x ++ y) = extDegree x + extDegree y := by simp [extDegree]

@[simp] theorem exponent_append (x y : List Letter) :
    exponent (x ++ y) = exponent x + exponent y := by simp [exponent]

theorem crosses_append (x y : List Letter) :
    crosses (x ++ y) = crosses x + crosses y + exponent x * extDegree y := by
  induction x with
  | nil => simp [crosses,exponent]
  | cons a x ih =>
    simp only [List.cons_append,crosses,ext_append,ih,exponent,List.map_cons,List.sum_cons]
    ring

def collapsed (x : List Letter) (a c : ℤ) : Letter :=
  (extDegree x + a, exponent x + 2*c)

theorem collapsed_crossings (left block right : List Letter) (a c : ℤ) :
    crosses block + crosses (left ++ collapsed block a c :: right) =
      crosses (left ++ block ++ right) + a * exponent left + 2*c*extDegree right := by
  repeat rw [crosses_append]
  simp only [crosses,collapsed,extDegree,List.map_cons,List.sum_cons,exponent_append]
  ring

theorem collapsed_exponents (left block right : List Letter) (a c : ℤ) :
    exponent (left ++ collapsed block a c :: right) =
      exponent (left ++ block ++ right) + 2*c := by
  simp only [collapsed,exponent,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  ring

theorem insertion_sign (k : Type*) [Field k]
    (left block right : List Letter) (a c δ : ℤ) (hδ : Even (δ-a)) :
    (-1 : k) ^ (crosses block + crosses (left ++ collapsed block a c :: right) +
      δ * (extDegree left + exponent left)) =
    (-1 : k) ^ (crosses (left ++ block ++ right) + δ * extDegree left) := by
  obtain ⟨j,hj⟩ := hδ
  have hδ : δ = a + j+j := by omega
  rw [collapsed_crossings]
  have split :
      crosses (left ++ block ++ right) + a * exponent left + 2*c*extDegree right +
        δ * (extDegree left + exponent left) =
      (crosses (left ++ block ++ right) + δ * extDegree left) +
        ((a+j)*exponent left+c*extDegree right)*2 := by
    linear_combination (exponent left) * hδ
  have eta : Even (((a+j)*exponent left+c*extDegree right)*2) := by
    refine ⟨(a+j)*exponent left+c*extDegree right, ?_⟩
    ring
  rw [split, zpow_add₀ (by norm_num : (-1:k) ≠ 0), eta.neg_one_zpow, mul_one]

theorem half_exponent_block (k : Type*) [Field k] [CharZero k]
    (block : List Letter) (a c : ℤ) :
    ((collapsed block a c).2 : k) / 2 = (exponent block : k) / 2 + (c : k) := by
  simp only [collapsed, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

theorem output_degree_parity (a c : ℤ) : Even ((a + 2*c) - a) := by
  refine ⟨c, ?_⟩
  ring

def desuspend (x : List Letter) : List Letter :=
  x.map (fun a => (a.1-1,a.2))

theorem desuspend_ext (x : List Letter) :
    extDegree (desuspend x) = extDegree x - (x.length : ℤ) := by
  induction x with
  | nil => simp [desuspend,extDegree]
  | cons a x ih =>
    simp only [desuspend,List.map_cons,extDegree,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one] at ih ⊢
    rw [ih]
    ring

theorem desuspend_exponent (x : List Letter) : exponent (desuspend x) = exponent x := by
  simp [desuspend,exponent,Function.comp_def]

theorem desuspend_collapsed (x : List Letter) (a c : ℤ) :
    collapsed (desuspend x) (a + (x.length : ℤ) - 1) c =
      ((collapsed x a c).1-1, (collapsed x a c).2) := by
  simp only [collapsed,desuspend_ext,desuspend_exponent]
  congr 1
  ring

theorem suspended_insertion_sign (k : Type*) [Field k]
    (left block right : List Letter) (a c δ : ℤ) (hδ : Even (δ-a)) :
    let L := desuspend left
    let B := desuspend block
    let R := desuspend right
    let a' := a + (block.length : ℤ) - 1
    let δ' := δ + (block.length : ℤ) - 1
    (-1 : k) ^ (crosses B + crosses (L ++ collapsed B a' c :: R) +
      δ' * (extDegree L + exponent L)) =
    (-1 : k) ^ (crosses (L ++ B ++ R) + δ' * extDegree L) := by
  apply insertion_sign
  convert hδ using 1
  ring

#print axioms desuspend_collapsed
#print axioms suspended_insertion_sign
#print axioms collapsed_crossings
#print axioms insertion_sign
#print axioms half_exponent_block
end HigherReconstruction.ContactFormal.Clifford
