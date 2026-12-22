import HigherReconstruction.PeifferBoothNativeRightCochainCut31

/-! Cycles and boundaries for the actual fixed-e subcomplex.  A primitive
of a fixed boundary is replaced by its e-cut in the very same source
degree. No change of the native right-linear differential is made. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
open MulOpposite
universe u

variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  (C : Corner T G) (D : NativeRightCochain31 (Module.End T G))

theorem nativeRightCochainCut_cycle_iff31 (n : ℤ)
    (x : C.NativeRightCut31 (D.X n)) :
    (C.nativeRightCochainCut31 D).d n x = 0 ↔ D.d n x.val = 0 := by
  constructor
  · intro h
    exact congrArg (fun z : C.NativeRightCut31 (D.X (n + 1)) => z.val) h
  · intro h
    exact Subtype.ext h

/-- A given native primitive has the explicit cut primitive x·e. -/
theorem nativeRightCochainCut_preimage31 (n : ℤ)
    (y : C.NativeRightCut31 (D.X (n + 1))) (a : D.X n)
    (h : D.d n a = y.val) :
    ∃ z : C.NativeRightCut31 (D.X n), z.val = op C.e • a ∧
      (C.nativeRightCochainCut31 D).d n z = y := by
  let z : C.NativeRightCut31 (D.X n) := ⟨op C.e • a, by
    change op C.e • (op C.e • a) = op C.e • a
    rw [← mul_smul, ← op_mul, C.e_idem]⟩
  refine ⟨z, rfl, Subtype.ext ?_⟩
  change D.d n (op C.e • a) = y.val
  have hy : op C.e • y.val = y.val := y.property
  rw [map_smul, h, hy]

theorem nativeRightCochainCut_boundary_iff31 (n : ℤ)
    (y : C.NativeRightCut31 (D.X (n + 1))) :
    (∃ z : C.NativeRightCut31 (D.X n), (C.nativeRightCochainCut31 D).d n z = y) ↔
      ∃ a : D.X n, D.d n a = y.val := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.val, congrArg (fun w : C.NativeRightCut31 (D.X (n + 1)) => w.val) hz⟩
  · rintro ⟨a, ha⟩
    obtain ⟨z, _, hz⟩ := C.nativeRightCochainCut_preimage31 D n y a ha
    exact ⟨z, hz⟩

theorem nativeRightCochainCut_exactAt31 (n : ℤ)
    (h : Function.Exact (D.d n) (D.d (n + 1))) :
    Function.Exact ((C.nativeRightCochainCut31 D).d n)
      ((C.nativeRightCochainCut31 D).d (n + 1)) := by
  intro y
  exact (C.nativeRightCochainCut_cycle_iff31 D (n + 1) y).trans
    ((h y.val).trans (C.nativeRightCochainCut_boundary_iff31 D n y).symm)

#print axioms nativeRightCochainCut_cycle_iff31
#print axioms nativeRightCochainCut_preimage31
#print axioms nativeRightCochainCut_boundary_iff31
#print axioms nativeRightCochainCut_exactAt31
end HigherReconstruction.FiniteQuotient.Corner
