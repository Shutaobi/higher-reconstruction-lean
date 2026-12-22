import HigherReconstruction.DiagonalBRTVNativePerfectTraceShiftedStalkFill31

/-! Clear a fixed actual qPerf right roof into the same prescribed shifted
coherent stalk, without assuming the chosen terminal arrow is invertible.
The lift of its denominator is in qAc, and the postclear identity is in
qPerf. Descending a shifted-stalk map to degree zero is a separate step. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeQPerf_traceRoof_shiftedStalkPostClear31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    {A B Z : BoundedCoh R} (s : B ⟶ Z) (a : A ⟶ Z)
    (hs : NativePerfectConeTrace31 R s)
    (x : (qPerf31 R).obj ((qAc R).obj A) ⟶ (qPerf31 R).obj ((qAc R).obj B))
    (hx : x ≫ (qPerf31 R).map ((qAc R).map s) = (qPerf31 R).map ((qAc R).map a)) :
    ∃ bound : ℤ, ∀ (C : Coh R) (r : ℤ), -r < bound →
      ∀ (j : (qAc R).obj B ⟶ (qAc R).obj (nativeShift31 (object C) r)),
        ∃ t : (qAc R).obj Z ⟶ (qAc R).obj (nativeShift31 (object C) r),
          (qAc R).map s ≫ t = j ∧
            x ≫ (qPerf31 R).map j = (qPerf31 R).map ((qAc R).map a ≫ t) := by
  obtain ⟨bound,hBound⟩ := actualNativePerfectConeTrace_shiftedStalkPostHits31 hLift hs
  refine ⟨bound,?_⟩
  intro C r hr j
  obtain ⟨t,ht⟩ := hBound C r hr j
  change (qAc R).map s ≫ t = j at ht
  refine ⟨t,ht,?_⟩
  calc
    _ = x ≫ ((qPerf31 R).map ((qAc R).map s) ≫ (qPerf31 R).map t) := by
      rw [← ht, CategoryTheory.Functor.map_comp]
    _ = (qPerf31 R).map ((qAc R).map a) ≫ (qPerf31 R).map t := by
      rw [← CategoryTheory.Category.assoc, hx]
    _ = _ := (CategoryTheory.Functor.map_comp _ _ _).symm

#print axioms actualNativeQPerf_traceRoof_shiftedStalkPostClear31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
