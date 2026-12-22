import HigherReconstruction.DiagonalBRTVNativeWordHZeroDoubleLocalization31

/-! On all ordinary R arrows the existing double-localized Word
functor has its literal zero-word ingress, including its objects. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

theorem nativeWordImageAfterPerf_ordinary_facEq31 :
    (qAc R ⋙ qPerf31 R) ⋙ wordImageAfterPerf31 k =
      wordHZeroChainFunctor31 k (nativePerfectK31 R) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B f
  first
  | exact wordImageAfterPerf_map_native31 k f
  | simpa using wordImageAfterPerf_map_native31 k f

#print axioms nativeWordImageAfterPerf_ordinary_facEq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
