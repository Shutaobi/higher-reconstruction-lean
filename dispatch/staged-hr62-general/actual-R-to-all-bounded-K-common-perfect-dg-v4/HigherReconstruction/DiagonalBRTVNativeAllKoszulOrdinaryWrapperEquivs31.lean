import HigherReconstruction.DiagonalBRTVNativeWordTableHZeroComparison31
import HigherReconstruction.DiagonalBRTVNativeKoszulSecondFunctor31
import Mathlib.CategoryTheory.Equivalence

/-! The two existing ordinary identifier changes used in the real
dg span preserve the literal source arrows. The standard Word H⁰
wrapper is an equivalence, and the R-to-K second comparison reads
the same composite of actual original projections. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]

namespace BoundedQuotient
variable (k) (K : BoundedCoh R → Prop)

theorem nativeWordStandardHZeroFunctor_isEquivalence31 :
    (nativeWordStandardHZeroFunctor31 k K).IsEquivalence := by
  let J := nativeWordStandardHZeroFunctor31 k K
  letI : J.Full where
    map_surjective {A B} f := (nativeWordStandardHZeroEquiv31 k K A.model B.model).surjective f
  letI : J.Faithful where
    map_injective {A B} := (nativeWordStandardHZeroEquiv31 k K A.model B.model).injective
  letI : J.EssSurj where
    mem_essImage A := ⟨⟨A.val⟩,⟨Iso.refl A⟩⟩
  exact {}
#print axioms nativeWordStandardHZeroFunctor_isEquivalence31
end BoundedQuotient

namespace Fibre
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700

theorem nativeKoszulAfterPerf_ordinary_facEq31 :
    (qAc R ⋙ qPerf31 R) ⋙ nativeKoszulAfterPerf31 s =
      nativeKoszulFunctor31 s ⋙ (q31 F ⋙ qKoszulPerf31 s) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B f
  first
  | exact nativeKoszulAfterPerf_map31 s f
  | simpa using nativeKoszulAfterPerf_map31 s f

#print axioms nativeKoszulAfterPerf_ordinary_facEq31
end Fibre
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
