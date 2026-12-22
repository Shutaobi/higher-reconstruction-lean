import D5ActualSectionsRestrictionOver

/-! The chart coefficient maps in the actual section equalizer.
All linear maps use one original source O-ring. Every coordinate is a
literal section restriction of the same T. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v}

def nativeActualSectionCoverTopEntry
    (U : X.Opens) (V : I → X.Opens) (hV : ∀ i, V i ≤ U) (T : X.Modules) :
    letI (i : I) : Module (chartRing U) (chartSections (V i) T) := nativeActualSectionModule U (V i) (hV i) T
    chartSections U T →ₗ[chartRing U] (∀ i, chartSections (V i) T) := by
  letI (i : I) : Module (chartRing U) (chartSections (V i) T) := nativeActualSectionModule U (V i) (hV i) T
  exact LinearMap.pi (fun i => nativeActualSectionsRestriction U (V i) (hV i) T)

def nativeActualSectionCoverEntryOver
    (U Q : X.Opens) (hQ : Q ≤ U) (V : I → X.Opens) (hV : ∀ i, V i ≤ Q) (T : X.Modules) :
    letI : Module (chartRing U) (chartSections Q T) := nativeActualSectionModule U Q hQ T
    letI (i : I) : Module (chartRing U) (chartSections (V i) T) :=
      nativeActualSectionModule U (V i) ((hV i).trans hQ) T
    chartSections Q T →ₗ[chartRing U] (∀ i, chartSections (V i) T) := by
  letI : Module (chartRing U) (chartSections Q T) := nativeActualSectionModule U Q hQ T
  letI (i : I) : Module (chartRing U) (chartSections (V i) T) :=
    nativeActualSectionModule U (V i) ((hV i).trans hQ) T
  exact LinearMap.pi (fun i => nativeActualSectionsRestrictionOver U Q (V i) hQ (hV i) T)

def nativeActualSectionCoverDifference
    (U : X.Opens) (V : I → X.Opens) (hV : ∀ i, V i ≤ U) (T : X.Modules) :
    letI (i : I) : Module (chartRing U) (chartSections (V i) T) := nativeActualSectionModule U (V i) (hV i) T
    letI (p : I × I) : Module (chartRing U) (chartSections (V p.1 ⊓ V p.2) T) :=
      nativeActualSectionModule U (V p.1 ⊓ V p.2) (inf_le_left.trans (hV p.1)) T
    (∀ i, chartSections (V i) T) →ₗ[chartRing U] (∀ p : I × I, chartSections (V p.1 ⊓ V p.2) T) := by
  letI (i : I) : Module (chartRing U) (chartSections (V i) T) := nativeActualSectionModule U (V i) (hV i) T
  letI (p : I × I) : Module (chartRing U) (chartSections (V p.1 ⊓ V p.2) T) :=
    nativeActualSectionModule U (V p.1 ⊓ V p.2) (inf_le_left.trans (hV p.1)) T
  refine LinearMap.pi (fun p => ?_)
  exact (nativeActualSectionsRestrictionOver U (V p.1) (V p.1 ⊓ V p.2) (hV p.1) inf_le_left T).comp
      (LinearMap.proj p.1) -
    (nativeActualSectionsRestrictionOver U (V p.2) (V p.1 ⊓ V p.2) (hV p.2) inf_le_right T).comp
      (LinearMap.proj p.2)

theorem nativeActualSectionCoverTopEntry_apply
    (U : X.Opens) (V : I → X.Opens) (hV : ∀ i, V i ≤ U) (T : X.Modules)
    (x : chartSections U T) (i : I) :
    nativeActualSectionCoverTopEntry U V hV T x i =
      nativeActualSectionsRestriction U (V i) (hV i) T x := rfl

theorem nativeActualSectionCoverEntryOver_apply
    (U Q : X.Opens) (hQ : Q ≤ U) (V : I → X.Opens) (hV : ∀ i, V i ≤ Q) (T : X.Modules)
    (x : chartSections Q T) (i : I) :
    nativeActualSectionCoverEntryOver U Q hQ V hV T x i =
      nativeActualSectionsRestriction Q (V i) (hV i) T x := rfl

theorem nativeActualSectionCoverDifference_apply
    (U : X.Opens) (V : I → X.Opens) (hV : ∀ i, V i ≤ U) (T : X.Modules)
    (x : ∀ i, chartSections (V i) T) (p : I × I) :
    nativeActualSectionCoverDifference U V hV T x p =
      nativeActualSectionsRestriction (V p.1) (V p.1 ⊓ V p.2) inf_le_left T (x p.1) -
      nativeActualSectionsRestriction (V p.2) (V p.1 ⊓ V p.2) inf_le_right T (x p.2) := rfl

#print axioms nativeActualSectionCoverTopEntry_apply
#print axioms nativeActualSectionCoverEntryOver_apply
#print axioms nativeActualSectionCoverDifference_apply
end HigherReconstruction.D5ActualAffine
end
