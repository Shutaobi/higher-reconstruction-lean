import HigherReconstruction.DiagonalBRTVNativeQPerfTraceShiftedPostClear31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31

/-! Keep the given traced denominator and numerator and its same
terminal stalk. The high window gives an extension in qAc, but the
uniqueness asserted here is only in the literal second localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open SYStalk.StalkBounded

universe u
variable {R : Type u} [CommRing R]

theorem actualNativeQPerf_traceRoof_shiftedStalkSinkUnique31
    {A B Z : BoundedCoh R} (s : B ⟶ Z) (a : A ⟶ Z)
    (hs : NativePerfectConeTrace31 R s)
    (x : (qPerf31 R).obj ((qAc R).obj A) ⟶ (qPerf31 R).obj ((qAc R).obj B))
    (hx : x ≫ (qPerf31 R).map ((qAc R).map s) = (qPerf31 R).map ((qAc R).map a)) :
    ∃ bound : ℤ, ∀ (C : Coh R) (r : ℤ), -r < bound →
      ∀ (j : (qAc R).obj B ⟶ (qAc R).obj (nativeShift31 (object C) r)),
        ∃ t : (qAc R).obj Z ⟶ (qAc R).obj (nativeShift31 (object C) r),
          (qAc R).map s ≫ t = j ∧
            x ≫ (qPerf31 R).map j = (qPerf31 R).map ((qAc R).map a ≫ t) ∧
            ∀ v : (qPerf31 R).obj ((qAc R).obj Z) ⟶
                (qPerf31 R).obj ((qAc R).obj (nativeShift31 (object C) r)),
              (qPerf31 R).map ((qAc R).map s) ≫ v = (qPerf31 R).map j →
                v = (qPerf31 R).map t := by
  obtain ⟨bound, h⟩ := actualNativeQPerf_traceRoof_shiftedStalkPostClear31
    (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) s a hs x hx
  refine ⟨bound, ?_⟩
  intro C r hr j
  obtain ⟨t, hts, hread⟩ := h C r hr j
  refine ⟨t, hts, hread, ?_⟩
  intro v hv
  letI : IsIso ((qPerf31 R).map ((qAc R).map s)) := nativePerfectConeTrace_inverts31 hs
  have ht : (qPerf31 R).map ((qAc R).map s) ≫ (qPerf31 R).map t = (qPerf31 R).map j := by
    rw [← CategoryTheory.Functor.map_comp, hts]
  exact (cancel_epi ((qPerf31 R).map ((qAc R).map s))).mp (hv.trans ht.symm)

#print axioms actualNativeQPerf_traceRoof_shiftedStalkSinkUnique31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
