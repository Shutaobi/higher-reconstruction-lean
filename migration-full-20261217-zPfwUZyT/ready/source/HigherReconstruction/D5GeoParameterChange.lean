import HigherReconstruction.D5GeoCentre

/-!
# The specific central parameter change T=t−cz/2

It is evaluated at the actual A_x over the zero arc. The conclusion
is precisely the cocentre obstruction in the moment lifting lemma,
not a declaration that a path algebra isomorphism exists.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

abbrev Target (K : Type*) [Field K] := Quot (0:K)
abbrev Ctr (K : Type*) [Field K] := ↥(Subalgebra.center (Base K) (Target K))

def scalar (K : Type*) [Field K] : Base K →+* Ctr K := algebraMap _ _
def constants (K : Type*) [Field K] : K →+* Ctr K := (scalar K).comp PowerSeries.C

def factor (c : K) : Base K := -(PowerSeries.C c * half)

variable [CharZero K]

def cycleZ (K : Type*) [Field K] [CharZero K] : Ctr K :=
  ⟨cycle (0:K),Subalgebra.mem_center_iff.mpr fun y => (central (0:K) y).symm⟩

def correction (c : K) : Ctr K := scalar K (factor c) * cycleZ K
def T (c : K) : Ctr K := scalar K t + correction c

theorem coe_correct (c : K) : (correction c : Target K) = factor c • cycle (0:K) := by
  rw [Algebra.smul_def]; rfl

theorem coe_T (c : K) :
    (T c : Target K) = algebraMap (Base K) (Target K) t - (PowerSeries.C c * half) • cycle (0:K) := by
  rw [T,Subalgebra.coe_add,coe_correct,factor,neg_smul,sub_eq_add_neg]; rfl

theorem cor_square (c : K) : correction c ^ 2 = 0 := by
  have e : cycleZ K ^ 2 = 0 := Subtype.ext (square (0:K))
  rw [correction,mul_pow,e,mul_zero]

theorem cor_killed (c : K) : (scalar K t)^2 * correction c = 0 := by
  have e : (scalar K t)^2 * cycleZ K = 0 := by
    rw [← map_pow]
    exact Subtype.ext (show (algebraMap (Base K) (Target K) (t^2)) * cycle (0:K) = 0 by
      rw [← Algebra.smul_def,killed])
  rw [correction,mul_left_comm,e,mul_zero]

theorem cor_support (c : K) :
    (correction c : Target K) * (diagram (ideal K) (x K)).E 0 = correction c := by
  rw [coe_correct,smul_mul_assoc]
  exact congrArg (fun y : Target K => factor c • y) ((diagram _ _).right_z half)

theorem factor_eq (c : K) : 2*2*t*factor c = -(PowerSeries.C c * (2*t)) := by
  rw [factor,mul_neg,show 2*2*(t:Base K)*(PowerSeries.C c*half) =
    PowerSeries.C c*(2*t)*(2*half) by ring,two_mul (half:Base K),halves,mul_one]

theorem contribution (c : K) :
    (2:Target K)*2*(scalar K t : Target K)*(correction c : Target K) =
      -(PowerSeries.C c * (2*t)) • cycle (0:K) := by
  let φ := algebraMap (Base K) (Target K)
  have h : (2:Target K) * 2 * (scalar K t : Target K) = φ (2*2*t) := by
    rw [map_mul,map_mul,map_ofNat];rfl
  rw [h,coe_correct,Algebra.smul_def,← mul_assoc]
  change φ (2*2*t) * φ (factor c) * cycle (0:K) = _
  rw [← map_mul,factor_eq,Algebra.smul_def]

def evaluated (c : K) : Target K :=
  (diagram (ideal K) (x K)).Evalue (Weyl.cartanArc (constants K) (T c) c)

theorem shifted (c : K) :
    evaluated c = diag₀ K (Weyl.diskArc c) - (PowerSeries.C c * (2*t)) • cycle (0:K) := by
  rw [evaluated,T,Diagram.eval_shift _ _ _ _ _ (cor_square c) (cor_killed c) (cor_support c),
    contribution,neg_smul,sub_eq_add_neg]
  have e : Weyl.cartanArc (constants K) (scalar K t) c = scalar K ∘ Weyl.diskArc c :=
    (Weyl.map_arc (scalar K) PowerSeries.C PowerSeries.X c).symm
  rw [e]
  exact congrArg (fun y => y + -((PowerSeries.C c*(2*t)) • cycle (0:K)))
    (value_base (ideal K) (x K) (Weyl.diskArc c))

theorem lift_condition (c : K) : tr₀ K (evaluated c) = 0 := by
  rw [shifted,map_sub,map_smul,trace_variation,sub_self]


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
