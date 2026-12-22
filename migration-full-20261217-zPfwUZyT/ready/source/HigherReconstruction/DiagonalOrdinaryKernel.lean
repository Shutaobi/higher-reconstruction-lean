import HigherReconstruction.DiagonalOrdinaryCorner

/-!
# Exact CAR kernel criterion on either side of B
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalPoint DiagonalPowerBoxes
open DiagonalResidue
variable [DecidableEq I] (b : I → P k I)
namespace Side
variable (t : Side)
abbrev layer (s : List I) (n : ℤ) := (car b t).W Finset.univ n s

theorem vanish (s : List I) (n : ℤ) (x : (unrestrict b).X n)
    (h : x ∈ layer b t s n) : small k I (cap t x.val) = 0 := by
  induction s generalizing x with
  | nil =>
    have hz := (small_zero b n x).mpr h
    cases t
    · rw [cap,(small k I).map_mul,hz,mul_zero]
    · rw [cap,(small k I).map_mul,hz,zero_mul]
  | cons i s ih =>
    obtain ⟨y,hy⟩ := ((car b t).cons_iff _ _ _ _ _).mp h
    have h' := ih _ hy
    rwa [Submodule.coe_sub,car_apply,cap_sub,cap_forget,sub_zero] at h'

theorem peel_left (s : List I) (hs : s.Nodup) :
    ∀ n (x : (unrestrict b).X n), small k I (op (P k I) s.reverse * x.val) = 0 →
      x ∈ layer b first s n := by
  induction s with
  | nil =>
    intro n x hx
    rw [List.reverse_nil,op_nil,one_mul] at hx
    exact (small_zero b n x).mp hx
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    intro n
    rw [show n=n-1+1 by omega]
    intro x hx
    apply (car b first).strip _ (n-1) _ _ hi
    apply ih hs
    rw [car_apply,idx,create,left_apply]
    rwa [List.reverse_cons,op_append,op_cons,op_nil,mul_one,mul_assoc] at hx

theorem peel_right (s : List I) (hs : s.Nodup) :
    ∀ n (x : (unrestrict b).X n), small k I (x.val * op (P k I) s) = 0 →
      x ∈ layer b second s n := by
  induction s with
  | nil =>
    intro n x hx
    rw [op_nil,mul_one] at hx
    exact (small_zero b n x).mp hx
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    intro n
    rw [show n=n-1+1 by omega]
    intro x hx
    apply (car b second).strip _ (n-1) _ _ hi
    apply ih hs
    rw [car_apply,idx,create,right_apply,parity_twist _ _ x.property,mul_assoc,← op_cons]
    unfold twist
    split
    · exact hx
    · have hn (a c : ordinary k I) : (-a)*c = -(a*c) := LinearMap.ext (fun _ => rfl)
      rw [hn,(small k I).map_neg,hx,neg_zero]

def order (I : Type*) [Fintype I] : Side → List I
  | first => (enumeration I).reverse
  | second => enumeration I

omit [DecidableEq I] in
theorem order_nodup : (order I t).Nodup := by
  cases t <;> simp [order,enumeration_nodup]

theorem order_full : (order I t).toFinset = Finset.univ := by
  ext i
  cases t <;> simp [order,enumeration_all]

theorem kernel_iff (n : ℤ) (x : (unrestrict b).X n) :
    x ∈ (car b t).kernel (order I t) n ↔ ∀ i, sample t x.val i = 0 := by
  rw [DiagonalCreation.Data.kernel,order_full,sample_zero]
  constructor
  · exact vanish b t (order I t) n x
  · intro hx
    cases t
    · apply peel_left b (order I first) (order_nodup first) n x
      rwa [order,List.reverse_reverse,op_full]
    · apply peel_right b (order I second) (order_nodup second) n x
      rwa [order,op_full]

theorem sample_exact (n : ℤ) (x : (unrestrict b).X (n+1))
    (hx : (unrestrict b).d (n+1) x = 0) (h : ∀ i, sample t x.val i = 0) :
    ∃ w : (unrestrict b).X n, (unrestrict b).d n w = x ∧ ∀ i, sample t w.val i = 0 := by
  obtain ⟨w,hw,hk⟩ := (car b t).kernel_exact (ordered b) (order I t) (order_nodup t)
    n x hx ((kernel_iff b t _ x).mpr h)
  exact ⟨w,hw,(kernel_iff b t _ w).mp hk⟩

#print axioms kernel_iff
#print axioms sample_exact
end Side
end
end HigherReconstruction.DiagonalOrdinary
