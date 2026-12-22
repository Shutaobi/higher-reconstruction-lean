import HigherReconstruction.PeifferLiteralNativeTaylorGammaJoin

/-! The exact degree −1 vacuum read on actual cycles, preserving their class in the original full dg algebra. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide
open PeifferLinear PeifferBridge TwoTerm
open D5Contact.Formal.Geometry
open scoped TensorProduct
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 220000

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

omit [Nontrivial W.words.fragment.H0] in
private theorem in1_out1_exact (q : W.piece 1) :
    W.in1 (W.out1 q.val) = q.val := by
  have h := congrArg (fun p : W.piece 1 => p.val) (W.degree1.apply_symm_apply q)
  change W.in1 (W.degree1.symm q) = q.val at h
  rw [W.degree1_inv] at h
  exact h

/-- The actual quadratic vacuum word is a cycle whenever the original
degree −1 element is, and realizes that very same element. -/
def actualVacuumCycle (q : W.piece 1) (h : W.d q.val = 0) :
    W.words.fragment.Z :=
  ⟨W.out1 q.val, by
    have e : W.i (W.words.d₁ (W.out1 q.val)) = 0 :=
      (W.d_in1 (W.out1 q.val)).symm.trans ((congrArg W.d (in1_out1_exact W q)).trans h)
    have hh := congrArg W.out0 e
    rw [W.out0_i,map_zero] at hh
    exact hh⟩

/-- Both the representative and its canonical H⁻¹ read use the original
vacuum projection and the actual `BarRead.negative_mk` map. -/
theorem actualVacuumCycle_exact (q : W.piece 1) (h : W.d q.val = 0) :
    let u := actualVacuumCycle W q h
    W.in1 u.val = q.val ∧
    (W.words.fragment.projectCycles u).val = actualBalancedRead W q.val ∧
    BarRead.negative W (W.words.fragment.projectCycles u) =
      Periodic.cls (full W) (-1) (BarRead.word W u) := by
  let u := actualVacuumCycle W q h
  exact ⟨in1_out1_exact W q,rfl,BarRead.negative_mk W u⟩

#print axioms actualVacuumCycle_exact
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
