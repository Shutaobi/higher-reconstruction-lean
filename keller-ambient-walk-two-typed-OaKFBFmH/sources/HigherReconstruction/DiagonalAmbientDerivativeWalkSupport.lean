import HigherReconstruction.DiagonalAmbientDerivativeWalkOne

/-! # Shared support proof for the actual corrected Hochschild cochain

Unary faces preserve arity, and the two end faces and binary faces lower
it by one. Thus no nonzero coefficient can occur on length ≥ 3. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalWeights DiagonalEnriched
  FormalDiagonalHessian FormalSeriesPartial DiagonalPowerBoxes

universe u v w
variable {k : Type u} [Field k]
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace Table.Walk
variable {S : Type w} {L : Table.{u,v,w} k S} {x y z : S} {p : ℤ}

def arity (u : Walk L x y) : ℕ :=
  Walk.rec (motive:=fun _ _ => ℕ) 0 (fun _ _ l => l+1) u

@[simp] theorem arity_nil (x : S) : arity (nil (L:=L) x) = 0 := rfl

@[simp] theorem arity_cons (a : (L.hom y z).X p) (u : Walk L x y) :
    arity (cons a u) = arity u+1 := rfl

theorem arity_append (v : Walk L y z) (u : Walk L x y) :
    arity (v.append u) = arity v+arity u := by
  induction v with
  | nil => rw [append_nil,arity_nil,zero_add]
  | cons a v ih => rw [append_cons,arity_cons,arity_cons,ih]; omega
end Table.Walk

namespace Z2
open Table (Walk)
open Table.Walk
variable {I : Type v} [DecidableEq I] {F : P k I} {S : Type w}
  (probe : S → Probe (R k I) (PointRecovery.curvature F)) (j : I)
  {x y z d : S} {p q n : ℤ}
local notation "L" => (model (algebraMap k (R k I)) probe)
local notation "f" => (chartCorrectedTerms probe j)

/-- The already defined corrected cochain has no coefficient of arity 2+. -/
theorem chartCorrectedTerms_many (u : Walk L x y) (e : u.deg+1=n)
    (hu : 2 ≤ u.arity) : f u e = 0 := by
  cases u with
  | nil =>
    have h : 2 ≤ (0 : ℕ) := hu
    omega
  | cons a u =>
    cases u with
    | nil =>
      have h : 2 ≤ (1 : ℕ) := hu
      omega
    | cons b u => rfl

theorem chartCorrected_slot_many (v : Walk L y z) (u : Walk L x d)
    (e : v.deg+(p-1+u.deg)+1=n) (a : (Table.hom L d y).X p)
    (hu : 2 ≤ v.arity+(u.arity+1)) : Table.Walk.Slot f v u e a = 0 := by
  unfold Table.Walk.Slot
  apply chartCorrectedTerms_many
  rw [arity_append,arity_cons]
  exact hu

private theorem chartCorrected_following_long (v : Walk L y z) (a : (Table.hom L d y).X p)
    (u : Walk L x d) (e : v.deg+(p-1+u.deg)+1+1=n)
    (hu : 3 ≤ v.arity+(u.arity+1)) : following f v a u e = 0 := by
  cases u with
  | nil =>
    have hv : 2 ≤ v.arity := by rw [arity_nil] at hu; omega
    rw [following_nil,finalFace,chartCorrectedTerms_many probe j v _ hv,
      map_zero,LinearMap.zero_apply,twist_zero,neg_zero]
  | cons b u =>
    have hslot : 2 ≤ v.arity+(u.arity+1) := by rw [arity_cons] at hu; omega
    rw [following_cons,collapse,chartCorrected_slot_many probe j v u _ _ hslot,
      twist_zero]

/-- One induction handles every internal face of every long word,
including an arbitrary literal prefix. -/
theorem chartCorrected_scan_long (u : Walk L x y) :
    ∀ {z : S} {n : ℤ} (v : Walk L y z)
      (e : v.deg+u.deg+1+1=n), 3 ≤ v.arity+u.arity → scan f v u e = 0 := by
  induction u with
  | nil =>
    intro z n v e _
    exact scan_nil f v e
  | cons a u ih =>
    intro z n v e hu
    have hl : 3 ≤ v.arity+(u.arity+1) := by simpa only [arity_cons] using hu
    have hslot : 2 ≤ v.arity+(u.arity+1) := by omega
    rw [scan_cons,Table.Walk.inside,chartCorrected_slot_many probe j v u _ _ hslot,
      twist_zero,neg_zero,chartCorrected_following_long probe j v a u e hl]
    simp only [zero_add]
    apply ih
    rw [arity_append,arity_cons,arity_nil]
    omega

theorem chartCorrected_rhs_long (u : Walk L x y) (e : u.deg+1+1=n)
    (hu : 3 ≤ u.arity) : rhs f u e = 0 := by
  cases u with
  | nil =>
    have h : 3 ≤ (0 : ℕ) := hu
    omega
  | cons a u =>
    have ht : 2 ≤ u.arity := by rw [arity_cons] at hu; omega
    rw [rhs,front_cons,chartCorrectedTerms_many probe j u _ ht,map_zero,twist_zero,
      zero_add]
    exact chartCorrected_scan_long probe j (.cons a u) (.nil _) _
      (by simpa only [arity_nil,zero_add] using hu)

/-- The Hochschild closure equation is identically zero at arity ≥ 3,
not a bounded sample or a collapse of the actual integer grading. -/
theorem chartCorrected_closed_many (u : Walk L x y) (e : u.deg+1=n)
    (hu : 3 ≤ u.arity) :
    (Table.hom L x y).d n (f u e) = rhs f u (congrArg (·+1) e) := by
  rw [chartCorrectedTerms_many probe j u e (by omega),map_zero,
    chartCorrected_rhs_long probe j u _ hu]

#print axioms Table.Walk.arity_append
#print axioms chartCorrectedTerms_many
#print axioms chartCorrected_scan_long
#print axioms chartCorrected_closed_many

end Z2
end HigherReconstruction.PointRecovery.Morita
end
