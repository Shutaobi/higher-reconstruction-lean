import D5ActualSectionCoverMaps
import D5ActualSectionCoverEqualizer

/-! Two exact rows of actual sections, both over the original source
O-ring. The upper row preserves its original Γ(U,T) module action. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v}

theorem nativeActualSectionCover_top_exact
    (U : X.Opens) (V : I → X.Opens) (hV : ∀ i, V i ≤ U) (cover : U ≤ ⨆ i, V i)
    (T : X.Modules) :
    Function.Injective (nativeActualSectionCoverTopEntry U V hV T) ∧
      Function.Exact (nativeActualSectionCoverTopEntry U V hV T)
        (nativeActualSectionCoverDifference U V hV T) := by
  letI (i : I) : Module (chartRing U) (chartSections (V i) T) :=
    nativeActualSectionModule U (V i) (hV i) T
  letI (p : I × I) : Module (chartRing U) (chartSections (V p.1 ⊓ V p.2) T) :=
    nativeActualSectionModule U (V p.1 ⊓ V p.2) (inf_le_left.trans (hV p.1)) T
  exact nativeActualSectionCover_injective_exact (B:=chartRing U)
    U V hV cover T (nativeActualSectionCoverTopEntry U V hV T)
    (nativeActualSectionCoverDifference U V hV T)
    (nativeActualSectionCoverTopEntry_apply U V hV T)
    (nativeActualSectionCoverDifference_apply U V hV T)

theorem nativeActualSectionCover_over_exact
    (U Q : X.Opens) (hQ : Q ≤ U) (V : I → X.Opens) (hV : ∀ i, V i ≤ Q) (cover : Q ≤ ⨆ i, V i)
    (T : X.Modules) :
    Function.Injective (nativeActualSectionCoverEntryOver U Q hQ V hV T) ∧
      Function.Exact (nativeActualSectionCoverEntryOver U Q hQ V hV T)
        (nativeActualSectionCoverDifference U V (fun i => (hV i).trans hQ) T) := by
  let inU (i : I) : V i ≤ U := (hV i).trans hQ
  letI : Module (chartRing U) (chartSections Q T) := nativeActualSectionModule U Q hQ T
  letI (i : I) : Module (chartRing U) (chartSections (V i) T) := nativeActualSectionModule U (V i) (inU i) T
  letI (p : I × I) : Module (chartRing U) (chartSections (V p.1 ⊓ V p.2) T) :=
    nativeActualSectionModule U (V p.1 ⊓ V p.2) (inf_le_left.trans (inU p.1)) T
  exact nativeActualSectionCover_injective_exact (B:=chartRing U)
    Q V hV cover T (nativeActualSectionCoverEntryOver U Q hQ V hV T)
    (nativeActualSectionCoverDifference U V inU T)
    (nativeActualSectionCoverEntryOver_apply U Q hQ V hV T)
    (nativeActualSectionCoverDifference_apply U V inU T)

#print axioms nativeActualSectionCover_top_exact
#print axioms nativeActualSectionCover_over_exact
end HigherReconstruction.D5ActualAffine
end
