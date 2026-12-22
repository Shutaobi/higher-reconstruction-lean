import HigherReconstruction.DiagonalPointVacuum

/-!
# The degree-zero test at the E₂₂ corner, including the lone-square case
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Corner
open CompletedDiagonalOperators DiagonalWeights DiagonalMixed DiagonalExterior
open ExteriorFiniteBasis FormalDiagonalHessian KoszulExteriorCone
universe u v
variable {A : Type u} [CommRing A] {I : Type v} [DecidableEq I]
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000
variable [Fintype I] {s : Option I} {U : Set I} {X Y : End A I}

omit [DecidableEq I] in
theorem weight_aug {n : ℤ} (h : wt n X) : Mono n (aug (X 1)) := by
  have r := h (vacuum (Fintype.card I)) (vacuum (Fintype.card I))
  rw [vacuum_pi,aug_coord,vacuum_weight,add_zero,sub_zero] at r
  exact r

omit [DecidableEq I] [Fintype I] in
theorem lower_swap (i j : I) (x : Fock A I) :
    lower A i (lower A j x) = -lower A j (lower A i x) :=
  eq_neg_of_add_eq_zero_left
    (DFunLike.congr_fun (contract_anticommutes (R:=Periodic A) (V:=I → Periodic A) (LinearMap.proj i) (LinearMap.proj j)) x)

omit [DecidableEq I] [Fintype I] in
theorem lower_nul (i : I) (x : Fock A I) : lower A i (lower A i x) = 0 :=
  DFunLike.congr_fun (contract_sq (R:=Periodic A) (V:=I → Periodic A) (LinearMap.proj i)) x

omit [DecidableEq I] [Fintype I] in
theorem all_lower {i : I} {x : Fock A I} (h : ∀ j, j ≠ i → lower A j x = 0) :
    ∀ j, lower A j (lower A i x) = 0 := by
  intro j
  by_cases e : j = i
  · subst j; exact lower_nul _ _
  · rw [lower_swap,h j e,map_zero,neg_zero]

omit [Fintype I] in
theorem all_trim {i : I} {x : Fock A I} (h : ∀ j, j ≠ i → lower A j x = 0) :
    ∀ j, lower A j (lower A i (raise A i x)) = 0 := by
  apply all_lower
  intro j hj
  rw [cross hj,h j hj,map_zero,neg_zero]

/-- Commutation with the linear part of the curved differential together
with annihilation in the second halves of the hyperbolic pairs. -/
structure Slice (s : Option I) (U : Set I) (X : End A I) : Prop where
  grade : wt 0 X
  kill : ∀ i ∈ U, lower A i * X = 0
  triv : ∀ i, i ∉ U → some i ≠ s → Commute (lower A i) X
  last : ∀ i, some i = s → ∃ r : Periodic A, IsUnit r ∧ Commute (lower A i + r • raise A i) X

namespace Slice
variable (h : Slice s U X)
include h

theorem ordinary (i : I) (hi : some i ≠ s) : lower A i (X 1) = 0 := by
  by_cases d : i ∈ U
  · exact DFunLike.congr_fun (h.kill i d) 1
  have u : lower A i (X 1) = X (lower A i 1) := DFunLike.congr_fun (h.triv i d hi).eq 1
  rw [u,lower_one,map_zero]

theorem all (i : I) : lower A i (X 1) = 0 := by
  by_cases hi : some i = s
  · have e := all_lower (i:=i) (x:=X 1) (fun j hj =>
      h.ordinary j (by rw [← hi]; exact fun e => hj (Option.some.inj e)))
    have g : wt 1 (lower A i * X) := by
      simpa only [add_zero] using (c_wt i).mul h.grade
    have t : aug (lower A i (X 1)) = 0 := (weight_aug g).odd_zero (by decide)
    rw [vacuum_line e,t,zero_smul]
  · exact h.ordinary i hi

theorem scalar : ∃ a : A, X 1 = algebraMap A (Periodic A) a • (1 : Fock A I) := by
  have g := weight_aug h.grade
  refine ⟨aug (X 1) 0, (vacuum_line h.all).trans ?_⟩
  exact congrArg (fun r : Periodic A => r • (1 : Fock A I)) g.pack

theorem last_zero (i : I) (hi : some i = s) (hx : X 1 = 0) : X (raise A i 1) = 0 := by
  obtain ⟨r,hr,he⟩ := h.last i hi
  have hh := DFunLike.congr_fun he.eq (1 : Fock A I)
  rw [Module.End.mul_apply,Module.End.mul_apply,hx,map_zero,LinearMap.add_apply,lower_one,
    zero_add,LinearMap.smul_apply,map_smul] at hh
  exact (hr.smul_eq_zero).mp hh.symm

theorem vanishes (hx : X 1 = 0) {x : Fock A I}
    (h0 : ∀ j, some j ≠ s → lower A j x = 0) : X x = 0 := by
  cases s with
  | none =>
    rw [vacuum_line (x:=x) (fun j => h0 j (by simp)),map_smul,hx,smul_zero]
  | some i =>
    have h1 : ∀ j, j ≠ i → lower A j x = 0 := fun j hj => h0 j (by simp [hj])
    have h2 := vacuum_line (all_lower h1)
    have h3 := vacuum_line (all_trim h1)
    rw [← cancel i x,map_add,h3,map_smul,hx,smul_zero,zero_add,h2,map_smul,map_smul,
      h.last_zero i rfl hx,smul_zero]

#print axioms scalar
#print axioms vanishes
end Slice
end HigherReconstruction.PointRecovery.Corner
end
