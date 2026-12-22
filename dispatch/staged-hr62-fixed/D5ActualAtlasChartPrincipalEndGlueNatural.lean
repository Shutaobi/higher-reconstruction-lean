import D5ActualAtlasChartPrincipalEndGlueLinear
import D5ActualAtlasEndGlueValue

/-! The actual original-X chart principal gluing is a local End of
the same sheaf, with evaluation on the original chart equal to the
supplied End of sections. No replacement T or affine carrier. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {j : Spec A ⟶ X}
  [IsOpenImmersion j] {T : X.Modules}

namespace NativeOriginalChartBasicEndFamily
variable (e : NativeOriginalChartBasicEndFamily j T)

theorem gluedValue_natural (U V : X.Opens) (h : V ≤ U) (hU : U ≤ j.opensRange)
    (x : chartSections U T) :
    e.gluedValue V (h.trans hU) (nativeActualSectionsRestriction U V h T x) =
      nativeActualSectionsRestriction U V h T (e.gluedValue U hU x) := by
  apply nativeActualSection_eq_of_chartBasicReads j V (h.trans hU) T
  intro i
  let W := nativeActualChartBasicOpen j i.val
  let k : nativeActualChartBasicBelow j U := ⟨i.val, i.property.trans h⟩
  let r := nativeActualSectionsRestriction V W i.property T
  let p := nativeActualSectionsRestriction U V h T
  let q := nativeActualSectionsRestriction U W k.property T
  change r (e.gluedValue V (h.trans hU) (p x)) = r (p (e.gluedValue U hU x))
  have read (y : chartSections U T) : q y = r (p y) :=
    nativeActualSectionsRestriction_comp_apply U V W h i.property T y
  calc
    _ = e.on i.val (r (p x)) := e.gluedValue_reads V (h.trans hU) (p x) i
    _ = e.on k.val (q x) := congrArg (e.on i.val) (read x).symm
    _ = q (e.gluedValue U hU x) := (e.gluedValue_reads U hU x k).symm
    _ = _ := read (e.gluedValue U hU x)

def asAtlasLocalEnd : AtlasLocalEnd T j.opensRange where
  on W h := e.gluedLinear W h
  natural W V h hW x := by
    change e.gluedValue V (h.trans hW) (T.val.map (homOfLE h).op x) =
      T.val.map (homOfLE h).op (e.gluedValue W hW x)
    simpa only [nativeActualSectionsRestriction_apply] using e.gluedValue_natural W V h hW x

#print axioms gluedValue_natural
#print axioms asAtlasLocalEnd
end NativeOriginalChartBasicEndFamily

namespace NativeOriginalChartSectionLocalizations
variable (L : NativeOriginalChartSectionLocalizations j T)
variable (f : Module.End (chartRing j.opensRange) (chartSections j.opensRange T))

theorem asAtlasLocalEnd_reads_actualTop : ((L.basicEndFamily f).asAtlasLocalEnd).on j.opensRange le_rfl = f := by
  apply LinearMap.ext
  intro x
  apply nativeActualSection_eq_of_chartBasicReads j j.opensRange le_rfl T
  intro i
  let e := L.basicEndFamily f
  let r := nativeActualSectionsRestriction j.opensRange (nativeActualChartBasicOpen j i.val) i.property T
  change r (e.gluedValue j.opensRange le_rfl x) = r (f x)
  exact (e.gluedValue_reads j.opensRange le_rfl x i).trans (L.basicEndFamily_reads_original f i.val x)

#print axioms asAtlasLocalEnd_reads_actualTop
end NativeOriginalChartSectionLocalizations
end HigherReconstruction.D5ActualAffine
end
