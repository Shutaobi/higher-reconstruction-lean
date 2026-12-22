import HigherReconstruction.PeifferBoothNativeRightCutExact31
import HigherReconstruction.DiagonalTowerComplex

/-! The underlying genuine integer-graded right-module cochain data over
the noncommutative source ring. The cut goes to the existing commutative
R-cochain model with the same successive differentials. No derived
localization or alternate quasi-isomorphism predicate is introduced. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
universe u

/-- Right modules are left modules over the actual opposite ring. -/
structure NativeRightCochain31 (Λ : Type u) [Ring Λ] where
  X : ℤ → Type u
  [group : ∀ n, AddCommGroup (X n)]
  [module : ∀ n, Module Λᵐᵒᵖ (X n)]
  d : ∀ n, X n →ₗ[Λᵐᵒᵖ] X (n+1)
  dd : ∀ n x, d (n+1) (d n x) = 0

attribute [instance] NativeRightCochain31.group NativeRightCochain31.module

variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  (C : Corner T G) (D : NativeRightCochain31 (Module.End T G))

/-- Use exactly the verified degreewise right-e cut and restriction of
the source differential; the square is checked in the native subtype. -/
def nativeRightCochainCut31 : DiagonalTower.Cochain.{u,u} T where
  X n := C.NativeRightCut31 (D.X n)
  d n := C.nativeRightCutMap31 (D.d n)
  dd n x := by
    apply Subtype.ext
    change D.d (n+1) (D.d n x.val) = 0
    exact D.dd n x.val

theorem nativeRightCochainCut_d_val31 (n : ℤ)
    (x : C.NativeRightCut31 (D.X n)) :
    ((C.nativeRightCochainCut31 D).d n x).val = D.d n x.val :=
  C.nativeRightCutMap_val31 (D.d n) x

theorem nativeRightCochainCut_subsingleton31 (n : ℤ) (h : Subsingleton (D.X n)) :
    Subsingleton ((C.nativeRightCochainCut31 D).X n) := by
  letI := h
  exact ⟨fun a b => Subtype.ext (Subsingleton.elim a.val b.val)⟩

theorem nativeRightCochainCut_bounds31 (lo hi : ℤ)
    (h : ∀ n : ℤ, n < lo ∨ hi < n → Subsingleton (D.X n)) :
    ∀ n : ℤ, n < lo ∨ hi < n → Subsingleton ((C.nativeRightCochainCut31 D).X n) :=
  fun n hn => C.nativeRightCochainCut_subsingleton31 D n (h n hn)

#print axioms nativeRightCochainCut31
#print axioms nativeRightCochainCut_d_val31
#print axioms nativeRightCochainCut_bounds31
end HigherReconstruction.FiniteQuotient.Corner
