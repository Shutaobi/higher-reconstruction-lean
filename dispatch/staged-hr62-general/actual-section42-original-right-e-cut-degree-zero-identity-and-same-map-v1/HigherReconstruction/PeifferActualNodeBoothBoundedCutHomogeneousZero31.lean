import HigherReconstruction.PeifferActualNodeBoothBoundedCutHomogeneous31
import HigherReconstruction.PeifferActualNodeBoothNativeRightChainCut31

/-! On the same bounded right-e cut, the degree-zero cycles of the
homogeneous map carry precisely the old literal chain map. In particular
the identity is the old identity on this same object. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open Characteristic.K.HExt.Polar.BRTV FiniteQuotient.Corner
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

section SameMap
variable {D E : ActualNodeBoothNativeRightCochain31 k} {loD hiD loE hiE : ℤ}
  (fd : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (D.X n))
  (sd : ∀ n : ℤ, n < loD ∨ hiD < n → Subsingleton (D.X n))
  (fe : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (E.X n))
  (se : ∀ n : ℤ, n < loE ∨ hiE < n → Subsingleton (E.X n))

def actualNodeBoothBoundedCutClosed31 (f : NativeRightChain31 D E) :
    {g : BoundedCoh.Homogeneous
      (actualNodeBoothNativeRightBoundedCut31 k D loD hiD fd sd)
      (actualNodeBoothNativeRightBoundedCut31 k E loE hiE fe se) 0 //
      BoundedCoh.delta 0 g = 0} :=
  BoundedCoh.ofChain (actualNodeBoothNativeRightChainCut31 k f)

theorem actualNodeBoothBoundedCutClosed_val31 (f : NativeRightChain31 D E) :
    (actualNodeBoothBoundedCutClosed31 k fd sd fe se f).val =
      actualNodeBoothBoundedCutHomogeneous31 k fd sd fe se 0 f.app := rfl

theorem actualNodeBoothBoundedCutClosed_chain31 (f : NativeRightChain31 D E) :
    BoundedCoh.chainFromCycle (actualNodeBoothBoundedCutClosed31 k fd sd fe se f).val
      (actualNodeBoothBoundedCutClosed31 k fd sd fe se f).property =
      actualNodeBoothNativeRightChainCut31 k f := rfl

end SameMap

theorem actualNodeBoothBoundedCutClosed_id31
    {D : ActualNodeBoothNativeRightCochain31 k} {lo hi : ℤ}
    (fd : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (D.X n))
    (sd : ∀ n : ℤ, n < lo ∨ hi < n → Subsingleton (D.X n)) :
    actualNodeBoothBoundedCutClosed31 k fd sd fd sd (nativeRightChainId31 D) =
      BoundedCoh.ofChain (A := actualNodeBoothNativeRightBoundedCut31 k D lo hi fd sd)
        (B := actualNodeBoothNativeRightBoundedCut31 k D lo hi fd sd)
        (DiagonalTower.Chain.id (actualNodeBoothNativeRightBoundedCut31 k D lo hi fd sd).cochain) := by
  exact congrArg
    (BoundedCoh.ofChain (A := actualNodeBoothNativeRightBoundedCut31 k D lo hi fd sd)
      (B := actualNodeBoothNativeRightBoundedCut31 k D lo hi fd sd))
    (actualNodeBoothNativeRightChainCut_id31 k D)

#print axioms actualNodeBoothBoundedCutClosed31
#print axioms actualNodeBoothBoundedCutClosed_val31
#print axioms actualNodeBoothBoundedCutClosed_chain31
#print axioms actualNodeBoothBoundedCutClosed_id31
end HigherReconstruction.ResidueDual.Node
end
