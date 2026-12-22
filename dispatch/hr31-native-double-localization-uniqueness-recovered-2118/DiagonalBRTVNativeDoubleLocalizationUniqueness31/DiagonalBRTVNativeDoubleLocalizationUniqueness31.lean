import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The actual two localizations are jointly strict for comparison
of functors out of the second category. In particular no separate
proof of agreement on arbitrary formal roofs is needed when there
is already strict agreement on the common native source. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u v w
variable {R : Type u} [CommRing R] {D : Type v} [Category.{w} D]

theorem nativeDoubleLocalization_unique31 (F G : SecondDerived31 R ⥤ D)
    (h : ((qAc R ⋙ qPerf31 R) ⋙ F) = ((qAc R ⋙ qPerf31 R) ⋙ G)) : F = G := by
  apply Localization.Construction.uniq (W:=perfectConeDerived31 R) F G
  apply Localization.Construction.uniq (W:=quasiIso R) (qPerf31 R ⋙ F) (qPerf31 R ⋙ G)
  rw [← Functor.assoc,← Functor.assoc,h]

#print axioms nativeDoubleLocalization_unique31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
