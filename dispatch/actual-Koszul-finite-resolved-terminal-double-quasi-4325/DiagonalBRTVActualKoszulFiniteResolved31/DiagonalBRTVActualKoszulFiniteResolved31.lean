import HigherReconstruction.DiagonalBRTVActualKoszulFiniteApproxAbove31
import HigherReconstruction.DiagonalBRTVActualKoszulApproxTruncQuasi31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionTruncCover31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionR31

/-! Every original bounded K object admits an actual bounded strict
quasi from an object whose canonical reduction unit is itself a
quasi. This finite statement is obtained by actual selected cells
and one actual lower truncation. No equivalence is chosen here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

theorem nativeKoszulReductionUnit_quasi_of_cover31 (A : KoszulBounded31 F)
    (h : Cover (nativeKoszulReductionProjectionP31 A)) :
    quasi31 F (nativeKoszulReductionUnit31 s A) := by
  have hq := h.quasi
  exact ⟨fun n y hy => hq.lift n y hy,fun n x hx hw => hq.detect n x hx hw⟩

theorem nativeKoszulFiniteResolved31 [IsDomain (P k I)] [IsNoetherianRing (P k I)]
    (hF : F ≠ 0) (B : KoszulBounded31 F) :
    ∃ U : KoszulBounded31 F, ∃ p : U ⟶ B,
      quasi31 F p ∧ quasi31 F (nativeKoszulReductionUnit31 s U) := by
  let a := B.base.lower
  obtain ⟨A,f,hCover,hHigh⟩ := nativeKoszulFiniteApproxAbove31 hF B (a-2)
  let U := actualKoszulGoodTrunc31 A a
  let p : U ⟶ B := nativeKoszulApproxTruncFactor31 f (le_refl a)
  exact ⟨U,p,nativeKoszulApproxTruncFactor_quasi31 f (le_refl a) hHigh,
    nativeKoszulReductionUnit_quasi_of_cover31 s U (nativeKoszulReductionGoodTruncCover31 A a hCover)⟩

#print axioms nativeKoszulReductionUnit_quasi_of_cover31
#print axioms nativeKoszulFiniteResolved31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
