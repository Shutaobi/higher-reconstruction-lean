import HigherReconstruction.DiagonalBRTVNativeWordChainQuasiRead31

/-! Every actual raw denominator inverted by the combined native Verdier
quotient is invertible on the chosen actual Word table. It need not be a
quasi-isomorphism already before the second localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem nativeWordChainCycle_invertible_of_doubleDenominator31 (f : A ⟶ B)
    (hf : IsIso ((qAc R ⋙ qPerf31 R).map f)) :
    (nativeWordTable31 k (nativePerfectK31 R)).Invertible
      (Table.degreeZero (nativeWordChainCycle31 k (nativePerfectK31 R) f)) := by
  let Kₚ := nativePerfectK31 R
  let F := wordHZeroChainFunctor31 k Kₚ
  let G := nativeWordStandardHZeroFunctor31 k Kₚ
  letI : IsIso ((qPerf31 R).map ((qAc R).map f)) := hf
  have hQ : IsIso ((wordImageAfterPerf31 k).map ((qPerf31 R).map ((qAc R).map f))) :=
    inferInstance
  letI : IsIso (F.map f) := (wordImageAfterPerf_map_native31 k f) ▸ hQ
  have hG : IsIso (G.map (F.map f)) := inferInstance
  have hread := nativeWordStandardChain_read31 k Kₚ f
  change G.map (F.map f) = Table.degreeZero (nativeWordChainCycle31 k Kₚ f) at hread
  exact (Table.originalHZero_isIso_iff31 (nativeWordTable31 k Kₚ)
    (Table.degreeZero (nativeWordChainCycle31 k Kₚ f))).mp (hread ▸ hG)

#print axioms nativeWordChainCycle_invertible_of_doubleDenominator31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
