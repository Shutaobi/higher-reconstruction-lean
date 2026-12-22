import HigherReconstruction.PeifferBoothNativeRightCochainCycles31
import HigherReconstruction.DiagonalCohomology

/-! Equality in the existing degreewise cohomology of the same e-cut.
The reverse test by the original differential is for fixed representatives,
not an injectivity statement before applying e. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
open MulOpposite
universe u

variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  (C : Corner T G) (D : NativeRightCochain31 (Module.End T G))

theorem nativeRightCochainCut_fixedCls_eq_iff_cut_boundary31 (n : ℤ)
    (x y : C.NativeRightCut31 (D.X (n + 1)))
    (hx : (C.nativeRightCochainCut31 D).d (n + 1) x = 0)
    (hy : (C.nativeRightCochainCut31 D).d (n + 1) y = 0) :
    DiagonalClasses.cls (C.nativeRightCochainCut31 D) (n + 1) ⟨x, hx⟩ =
      DiagonalClasses.cls (C.nativeRightCochainCut31 D) (n + 1) ⟨y, hy⟩ ↔
      ∃ z : C.NativeRightCut31 (D.X n), (C.nativeRightCochainCut31 D).d n z = x - y :=
  (DiagonalClasses.cls_eq (D := C.nativeRightCochainCut31 D) (n := n + 1)
    ⟨x, hx⟩ ⟨y, hy⟩).trans
    (DiagonalEnriched.boundary_at (D := C.nativeRightCochainCut31 D) (n := n) (x - y))

theorem nativeRightCochainCut_fixedCls_eq_iff_native_boundary31 (n : ℤ)
    (x y : C.NativeRightCut31 (D.X (n + 1)))
    (hx : (C.nativeRightCochainCut31 D).d (n + 1) x = 0)
    (hy : (C.nativeRightCochainCut31 D).d (n + 1) y = 0) :
    DiagonalClasses.cls (C.nativeRightCochainCut31 D) (n + 1) ⟨x, hx⟩ =
      DiagonalClasses.cls (C.nativeRightCochainCut31 D) (n + 1) ⟨y, hy⟩ ↔
      ∃ a : D.X n, D.d n a = x.val - y.val :=
  (C.nativeRightCochainCut_fixedCls_eq_iff_cut_boundary31 D n x y hx hy).trans
    (C.nativeRightCochainCut_boundary_iff31 D n (x - y))

/-- The specified e-projection, as a representative in the fixed subtype. -/
def nativeRightCochainCutProjectRep31 (n : ℤ) (a : D.X n) : C.NativeRightCut31 (D.X n) :=
  ⟨op C.e • a, by
    change op C.e • (op C.e • a) = op C.e • a
    rw [← mul_smul, ← op_mul, C.e_idem]⟩

theorem nativeRightCochainCut_projectRep_cycle31 (n : ℤ) (x : D.X n)
    (h : D.d n x = 0) :
    (C.nativeRightCochainCut31 D).d n (C.nativeRightCochainCutProjectRep31 D n x) = 0 := by
  apply (C.nativeRightCochainCut_cycle_iff31 D n _).mpr
  change D.d n (op C.e • x) = 0
  rw [map_smul, h, smul_zero]

theorem nativeRightCochainCut_projected_cls_eq31 (n : ℤ)
    (x y : D.X (n + 1)) (hx : D.d (n + 1) x = 0) (hy : D.d (n + 1) y = 0)
    (h : ∃ a : D.X n, D.d n a = x - y) :
    DiagonalClasses.cls (C.nativeRightCochainCut31 D) (n + 1)
        ⟨C.nativeRightCochainCutProjectRep31 D (n + 1) x,
          C.nativeRightCochainCut_projectRep_cycle31 D (n + 1) x hx⟩ =
      DiagonalClasses.cls (C.nativeRightCochainCut31 D) (n + 1)
        ⟨C.nativeRightCochainCutProjectRep31 D (n + 1) y,
          C.nativeRightCochainCut_projectRep_cycle31 D (n + 1) y hy⟩ := by
  refine (C.nativeRightCochainCut_fixedCls_eq_iff_native_boundary31 D n
    (C.nativeRightCochainCutProjectRep31 D (n + 1) x)
    (C.nativeRightCochainCutProjectRep31 D (n + 1) y)
    (C.nativeRightCochainCut_projectRep_cycle31 D (n + 1) x hx)
    (C.nativeRightCochainCut_projectRep_cycle31 D (n + 1) y hy)).mpr ?_
  obtain ⟨a, ha⟩ := h
  refine ⟨op C.e • a, ?_⟩
  change D.d n (op C.e • a) = op C.e • x - op C.e • y
  rw [map_smul, ha, smul_sub]

#print axioms nativeRightCochainCut_fixedCls_eq_iff_cut_boundary31
#print axioms nativeRightCochainCut_fixedCls_eq_iff_native_boundary31
#print axioms nativeRightCochainCut_projectRep_cycle31
#print axioms nativeRightCochainCut_projected_cls_eq31
end HigherReconstruction.FiniteQuotient.Corner
