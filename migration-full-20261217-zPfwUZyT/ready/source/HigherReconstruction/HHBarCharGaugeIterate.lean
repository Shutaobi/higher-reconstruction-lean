import HigherReconstruction.HHBarCharGauge

/-! Iterated commutator formula on the canonical lift of the unit. -/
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

variable {F H : Op k A}
namespace Valid


theorem zero (D : RawDG k g) : Valid D 0 0 where
  level _ := Submodule.zero_mem _
  vanish _ := map_zero _
  lrule _ _ _ := by simp
  rrule _ _ _ := by simp
  chain _ := by simp

theorem add (h : Valid D x F) (j : Valid D y H) : Valid D (x+y) (F+H) where
  level w := Submodule.add_mem _ (h.level w) (j.level w)
  vanish w := by rw [LinearMap.add_apply,map_add,h.vanish w,j.vanish w,zero_add]
  lrule a _ w := by rw [LinearMap.add_apply,LinearMap.add_apply,map_add,h.lrule a w,j.lrule a w]
  rrule a _ w := by rw [LinearMap.add_apply,LinearMap.add_apply,map_add,h.rrule a w,j.rrule a w]
  chain w := by
    rw [LinearMap.add_apply,map_add,h.chain w,j.chain w,LinearMap.add_apply,left_add,right_add]
    abel

variable (h : Valid D x H) (E : StrictUnit D)

def term (E : StrictUnit D) (H : Op k A) (n : ℕ) : V k A :=
  H^[n] (E.sectionMap E.e)

theorem zero_term : term E H 0 = E.sectionMap E.e := rfl

theorem succ_term (n : ℕ) : term E H (n+1) = H (term E H n) :=
  Function.iterate_succ_apply' _ _ _

include h
theorem level_term (n : ℕ) : term E H n ∈ piece k g 0 := by
  induction n with
  | zero => exact section_mem D E E.grade
  | succ n ih => rw [succ_term]; exact h.level ih

theorem vanish_term (n : ℕ) : aug D (term E H (n+1)) = 0 := by
  rw [succ_term];exact h.vanish (h.level_term E n).1

theorem deriv_term (n : ℕ) :
    bd D (term E H (n+1)) =
      ((n+1 : ℕ) : k) • (left D x (term E H n) + right D x (term E H n)) := by
  induction n with
  | zero =>
    rw [succ_term,h.chain (h.level_term E 0),zero_term,E.section_d,E.closed,map_zero,map_zero,
      zero_add,Nat.zero_add,Nat.cast_one,one_smul]
  | succ n ih =>
    rw [succ_term,h.chain (h.level_term E (n+1)),ih,map_smul,map_add,
      h.lrule _ (h.level_term E n).1,h.rrule _ (h.level_term E n).1,
      ← succ_term,Nat.cast_add (n+1),Nat.cast_one,add_smul,one_smul]

#print axioms add
#print axioms deriv_term
end Valid
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
