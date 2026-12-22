import HigherReconstruction.DiagonalBRTVActualKoszulFiniteResolved31

/-! Essential surjectivity on the original first-derived categories,
using the two real quasi arrows from finite resolution and the same
coefficient reduction. The displayed inverse is the native q31
inverse of the canonical unit, not a chosen comparison theorem. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable [IsDomain (P k I)] [IsNoetherianRing (P k I)] (hF : F ≠ 0)

include hF in
theorem nativeKoszulDerived_essSurj31 : (nativeKoszulDerived31 s).EssSurj where
  mem_essImage X := by
    obtain ⟨A,rfl⟩ := (Localization.Construction.objEquiv (quasi31 F)).surjective X
    obtain ⟨U,p,hp,hη⟩ := nativeKoszulFiniteResolved31 s hF A
    let Q := q31 F
    let η := nativeKoszulReductionUnit31 s U
    letI : IsIso (Q.map p) := q31_inverts (F:=F) p hp
    letI : IsIso (Q.map η) := q31_inverts (F:=F) η hη
    refine ⟨(qAc R).obj (nativeKoszulReductionBoundedR31 s U),?_⟩
    exact ⟨(asIso (Q.map η)).symm ≪≫ asIso (Q.map p)⟩

#print axioms nativeKoszulDerived_essSurj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
