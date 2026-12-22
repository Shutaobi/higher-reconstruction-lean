import HigherReconstruction.PeifferBoothNativeRightCochainCut31
import HigherReconstruction.PeifferActualNodeBoothNativeRightFinite31

/-! The same completed-node right-Lambda complex cuts to its genuine
R-cochain complex. Already supplied finite terms and support bounds
remain valid, but no quasi-isomorphism or projectivity is presumed. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

abbrev ActualNodeBoothNativeRightCochain31 :=
  FiniteQuotient.Corner.NativeRightCochain31 (ActualNodeBoothLambda31 k)

variable (D : ActualNodeBoothNativeRightCochain31 k)

abbrev actualNodeBoothNativeRightCochainCut31 : DiagonalTower.Cochain.{u,u} (ground k).R :=
  (C (ground k).R (ground k).G).nativeRightCochainCut31 D

theorem actualNodeBoothNativeRightCochainCut_d_val31 (n : ℤ)
    (x : (C (ground k).R (ground k).G).NativeRightCut31 (D.X n)) :
    ((actualNodeBoothNativeRightCochainCut31 k D).d n x).val = D.d n x.val :=
  (C (ground k).R (ground k).G).nativeRightCochainCut_d_val31 D n x

theorem actualNodeBoothNativeRightCochainCut_finite31
    (h : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (D.X n)) (n : ℤ) :
    Module.Finite (ground k).R ((actualNodeBoothNativeRightCochainCut31 k D).X n) := by
  letI := h n
  exact actualNodeBoothNativeRightCut_finite31 k (D.X n)

theorem actualNodeBoothNativeRightCochainCut_bounds31 (lo hi : ℤ)
    (h : ∀ n : ℤ, n < lo ∨ hi < n → Subsingleton (D.X n)) :
    ∀ n : ℤ, n < lo ∨ hi < n → Subsingleton ((actualNodeBoothNativeRightCochainCut31 k D).X n) :=
  (C (ground k).R (ground k).G).nativeRightCochainCut_bounds31 D lo hi h

#print axioms actualNodeBoothNativeRightCochainCut_d_val31
#print axioms actualNodeBoothNativeRightCochainCut_finite31
#print axioms actualNodeBoothNativeRightCochainCut_bounds31
end HigherReconstruction.ResidueDual.Node
