import HigherReconstruction.HHBarCharGaugeIterate

/-!
Finite exponential coevaluation. The endpoint equation below is exact
over the field, not a congruence modulo t^N. Finiteness is required
on the orbit of the diagonal unit only.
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

variable {F H : Op k A}
namespace Valid

variable (h : Valid D x H) (E : StrictUnit D)


def scaled (E : StrictUnit D) (H : Op k A) (t : k) (n : ℕ) : V k A :=
  ((-t)^n / (n.factorial:k)) • term E H n

def jet (E : StrictUnit D) (H : Op k A) (t : k) (N : ℕ) : V k A :=
  ∑ r ∈ Finset.range (N+1),scaled E H t r

variable (t : k) (N : ℕ)

theorem start : scaled E H t 0 = E.sectionMap E.e := by
  rw [scaled,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul,zero_term]

theorem edge : bd D (scaled E H t 0) = 0 := by rw [start,E.section_d,E.closed,map_zero]

include h
theorem jet_grade : jet E H t N ∈ piece k g 0 := by
  exact Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (h.level_term E r))

theorem jet_unit : aug D (jet E H t N) = E.e := by
  rw [jet,map_sum,Finset.sum_eq_single 0]
  · rw [start,E.section_aug]
  · rintro (_|n) _ e
    · contradiction
    · rw [scaled,map_smul,h.vanish_term E,smul_zero]
  · simp

variable [CharZero k]

omit h in
theorem lower_scalar (n : ℕ) :
    (-t)^(n+1) / ((n+1).factorial:k) * ((n+1:ℕ):k) =
      -t * ((-t)^n / (n.factorial:k)) := by
  have hn : ((n+1 : ℕ):k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ',←mul_div_assoc]
  rw [div_mul_eq_mul_div,mul_comm ((-t) * _),mul_div_mul_left _ _ hn]

theorem lower (n : ℕ) :
    bd D (scaled E H t (n+1)) =
      -t • (left D x (scaled E H t n) + right D x (scaled E H t n)) := by
  rw [scaled,scaled,map_smul,h.deriv_term E,smul_smul,lower_scalar,map_smul,map_smul,
    ←smul_add,smul_smul]

theorem jet_identity (last : term E H (N+1) = 0) :
    bd D (jet E H t N) = -t • (left D x (jet E H t N) + right D x (jet E H t N)) := by
  have e : jet E H t N = ∑ r ∈ Finset.range (N+1+1),scaled E H t r := by
    rw [Finset.sum_range_succ,show scaled E H t (N+1)=0 by rw [scaled,last,smul_zero],add_zero]
    rfl
  conv_lhs => rw [e]
  rw [map_sum,Finset.sum_range_succ',edge,add_zero,jet,map_sum,map_sum,
    ←Finset.sum_add_distrib,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun r _ => h.lower E t r)

#print axioms jet_grade
#print axioms jet_unit
#print axioms jet_identity
end Valid
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
