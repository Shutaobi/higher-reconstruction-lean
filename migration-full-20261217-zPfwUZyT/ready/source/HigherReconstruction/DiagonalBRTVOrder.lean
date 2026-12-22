import HigherReconstruction.DiagonalBRTVComplete
noncomputable section
namespace HigherReconstruction.PointRecovery.Newton
universe u v w z
variable {A : Type u} [CommRing A] {J : Ideal A}
    {E : Type v} [AddCommGroup E] [Module A E]
    {N : Type w} [AddCommGroup N] [Module A N]
    {T : Type z} [AddCommGroup T] [Module A T]
    {i j : ℕ}
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 3500


abbrev filtration (J : Ideal A) (E : Type*) [AddCommGroup E] [Module A E]
    (i : ℕ) : Submodule A E := J^i • (⊤ : Submodule A E)

theorem all (J : Ideal A) (x : E) : x ∈ filtration J E 0 := by
  rw [filtration,pow_zero,one_smul]
  exact Submodule.mem_top

theorem mono (e : i ≤ j) : filtration J E j ≤ filtration J E i :=
  Submodule.smul_mono (Ideal.pow_le_pow_right e) le_rfl

theorem map (f : E →ₗ[A] N) {x : E} (h : x ∈ filtration J E i) :
    f x ∈ filtration J N i := by
  refine Submodule.smul_induction_on (p:=fun x => f x ∈ filtration J N i) h ?_ ?_
  · intro c hc y _
    rw [map_smul]
    exact Submodule.smul_mem_smul hc Submodule.mem_top
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem bilinear (f : E →ₗ[A] N →ₗ[A] T) {x : E} {y : N}
    (h : x ∈ filtration J E i) (g : y ∈ filtration J N j) :
    f x y ∈ filtration J T (i+j) := by
  rw [filtration,pow_add,Submodule.mul_smul]
  refine Submodule.smul_induction_on (p:=fun x => f x y ∈ J^i • filtration J T j) h ?_ ?_
  · intro c hc z _
    rw [map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem_smul hc (map (f z) g)
  · intro a b ha hb
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ ha hb

theorem convergence [IsAdicComplete J E] (x : ℕ → E)
    (h : ∀ n, x (n+1) - x n ∈ filtration J E n) :
    ∃ y, ∀ n, y - x n ∈ filtration J E n := by
  have e {m n : ℕ} (t : m ≤ n) : x n - x m ∈ filtration J E m := by
    induction n,t using Nat.le_induction with
    | base => rw [sub_self];exact Submodule.zero_mem _
    | succ n t ih =>
      rw [← sub_add_sub_cancel (x (n+1)) (x n) (x m)]
      exact Submodule.add_mem _ (mono t (h n)) ih
  obtain ⟨y,hy⟩ := IsPrecomplete.prec (I:=J) (f:=x) inferInstance
    (fun t => (SModEq.sub_mem.mpr (e t)).symm)
  exact ⟨y,fun n => SModEq.sub_mem.mp (hy n).symm⟩

#print axioms bilinear
#print axioms convergence
end HigherReconstruction.PointRecovery.Newton
end
