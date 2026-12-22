import D5ActualSectionCoverMaps

/-! Cut the exact same finite open cover by a genuine subopen.
The vertical maps are the coordinatewise literal section restrictions
of one T, including on every ordered pair overlap. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v}

abbrev nativeActualCutCover (W : X.Opens) (V : I → X.Opens) (i : I) : X.Opens := W ⊓ V i
abbrev nativeActualCoverPair (V : I → X.Opens) (p : I × I) : X.Opens := V p.1 ⊓ V p.2

theorem nativeActualCutCover_bounds
    (W : X.Opens) (V : I → X.Opens) (i : I) : nativeActualCutCover W V i ≤ W := inf_le_left

theorem nativeActualCutCover_into
    (W : X.Opens) (V : I → X.Opens) (i : I) : nativeActualCutCover W V i ≤ V i := inf_le_right

theorem nativeActualCutCover_pair_into
    (W : X.Opens) (V : I → X.Opens) (p : I × I) :
    nativeActualCoverPair (nativeActualCutCover W V) p ≤ nativeActualCoverPair V p :=
  inf_le_inf (nativeActualCutCover_into W V p.1) (nativeActualCutCover_into W V p.2)

theorem nativeActualCutCover_covers (U W : X.Opens) (hW : W ≤ U)
    (V : I → X.Opens) (cover : U ≤ ⨆ i, V i) : W ≤ ⨆ i, nativeActualCutCover W V i := by
  intro x hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover (hW hx))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨hx, hi⟩⟩

def nativeActualCoverVertical
    (U W : X.Opens) (hW : W ≤ U) (V : I → X.Opens) (hV : ∀ i, V i ≤ U) (T : X.Modules) :
    letI (i : I) : Module (chartRing U) (chartSections (V i) T) :=
      nativeActualSectionModule U (V i) (hV i) T
    letI (i : I) : Module (chartRing U) (chartSections (nativeActualCutCover W V i) T) :=
      nativeActualSectionModule U (nativeActualCutCover W V i) ((nativeActualCutCover_bounds W V i).trans hW) T
    (∀ i, chartSections (V i) T) →ₗ[chartRing U] (∀ i, chartSections (nativeActualCutCover W V i) T) := by
  letI (i : I) : Module (chartRing U) (chartSections (V i) T) :=
    nativeActualSectionModule U (V i) (hV i) T
  letI (i : I) : Module (chartRing U) (chartSections (nativeActualCutCover W V i) T) :=
    nativeActualSectionModule U (nativeActualCutCover W V i) ((nativeActualCutCover_bounds W V i).trans hW) T
  exact LinearMap.pi (fun i =>
    (nativeActualSectionsRestrictionOver U (V i) (nativeActualCutCover W V i) (hV i)
      (nativeActualCutCover_into W V i) T).comp (LinearMap.proj i))

def nativeActualCoverPairVertical
    (U W : X.Opens) (hW : W ≤ U) (V : I → X.Opens) (hV : ∀ i, V i ≤ U) (T : X.Modules) :
    letI (p : I × I) : Module (chartRing U) (chartSections (nativeActualCoverPair V p) T) :=
      nativeActualSectionModule U (nativeActualCoverPair V p) (inf_le_left.trans (hV p.1)) T
    letI (p : I × I) : Module (chartRing U) (chartSections (nativeActualCoverPair (nativeActualCutCover W V) p) T) :=
      nativeActualSectionModule U (nativeActualCoverPair (nativeActualCutCover W V) p)
        (inf_le_left.trans ((nativeActualCutCover_bounds W V p.1).trans hW)) T
    (∀ p : I × I, chartSections (nativeActualCoverPair V p) T) →ₗ[chartRing U]
      (∀ p : I × I, chartSections (nativeActualCoverPair (nativeActualCutCover W V) p) T) := by
  letI (p : I × I) : Module (chartRing U) (chartSections (nativeActualCoverPair V p) T) :=
    nativeActualSectionModule U (nativeActualCoverPair V p) (inf_le_left.trans (hV p.1)) T
  letI (p : I × I) : Module (chartRing U) (chartSections (nativeActualCoverPair (nativeActualCutCover W V) p) T) :=
    nativeActualSectionModule U (nativeActualCoverPair (nativeActualCutCover W V) p)
      (inf_le_left.trans ((nativeActualCutCover_bounds W V p.1).trans hW)) T
  exact LinearMap.pi (fun p =>
    (nativeActualSectionsRestrictionOver U (nativeActualCoverPair V p)
      (nativeActualCoverPair (nativeActualCutCover W V) p) (inf_le_left.trans (hV p.1))
      (nativeActualCutCover_pair_into W V p) T).comp (LinearMap.proj p))

theorem nativeActualCoverVertical_apply
    (U W : X.Opens) (hW : W ≤ U) (V : I → X.Opens) (hV : ∀ i, V i ≤ U) (T : X.Modules)
    (x : ∀ i, chartSections (V i) T) (i : I) :
    nativeActualCoverVertical U W hW V hV T x i =
      nativeActualSectionsRestriction (V i) (nativeActualCutCover W V i) (nativeActualCutCover_into W V i) T (x i) := rfl

theorem nativeActualCoverPairVertical_apply
    (U W : X.Opens) (hW : W ≤ U) (V : I → X.Opens) (hV : ∀ i, V i ≤ U) (T : X.Modules)
    (x : ∀ p : I × I, chartSections (nativeActualCoverPair V p) T) (p : I × I) :
    nativeActualCoverPairVertical U W hW V hV T x p =
      nativeActualSectionsRestriction (nativeActualCoverPair V p) (nativeActualCoverPair (nativeActualCutCover W V) p)
        (nativeActualCutCover_pair_into W V p) T (x p) := rfl

#print axioms nativeActualCutCover_covers
#print axioms nativeActualCoverVertical_apply
#print axioms nativeActualCoverPairVertical_apply
end HigherReconstruction.D5ActualAffine
end
