import D5ActualMarkedScalarBasis
import D5ActualAtlasChartPrincipalBasis

/-! The union of the literal principal bases of the actual affine atlas
covers every open by basis elements contained in that open. Hence a family
of checked marked projections on those actual basis elements gives the
same marked-scalar basis, without a second choice of T. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v}
variable {A : I → CommRingCat.{u}}
variable (κ : ∀ i : I, Spec (A i) ⟶ X) [∀ i : I, IsOpenImmersion (κ i)]

abbrev nativeActualAtlasBasicOpen (b : Σ i : I, A i) : X.Opens :=
  nativeActualChartBasicOpen (κ b.1) b.2

theorem nativeActualAtlas_coverByBasicBelow
    (cover : (⨆ i : I, (κ i).opensRange) = ⊤) (W : X.Opens) :
    W ≤ ⨆ b : {b : Σ i : I, A i // nativeActualAtlasBasicOpen κ b ≤ W},
      nativeActualAtlasBasicOpen κ b.val := by
  intro x hx
  have hx₀ : x ∈ (⨆ i : I, (κ i).opensRange) := by rw [cover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx₀
  let V := W ⊓ (κ i).opensRange
  have hv : x ∈ V := ⟨hx, hi⟩
  have inBasic := (nativeActualChart_coverByBasicBelow (κ i) V inf_le_right) hv
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp inBasic
  let b' : {b : Σ i : I, A i // nativeActualAtlasBasicOpen κ b ≤ W} :=
    ⟨⟨i, b.val⟩, b.property.trans inf_le_left⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨b', hb⟩

def NativeActualMarkedScalarBasis.ofPrincipalAtlas
    (cover : (⨆ i : I, (κ i).opensRange) = ⊤)
    (j : nativeStructureModule X ⟶ T) (e : End T)
    (p : ∀ b : Σ i : I, A i,
      chartSections (nativeActualAtlasBasicOpen κ b) T →ₗ[chartRing (nativeActualAtlasBasicOpen κ b)]
        chartRing (nativeActualAtlasBasicOpen κ b))
    (split : ∀ (b : Σ i : I, A i) (r : chartRing (nativeActualAtlasBasicOpen κ b)),
      p b (j.val.app (op (nativeActualAtlasBasicOpen κ b)) r) = r)
    (mark : ∀ (b : Σ i : I, A i) (x : chartSections (nativeActualAtlasBasicOpen κ b) T),
      j.val.app (op (nativeActualAtlasBasicOpen κ b)) (p b x) =
        evalLinear (nativeActualAtlasBasicOpen κ b) T e x) :
    NativeActualMarkedScalarBasis (Σ i : I, A i) j e where
  V := nativeActualAtlasBasicOpen κ
  cover := nativeActualAtlas_coverByBasicBelow κ cover
  project := p
  retract := split
  marked := mark

#print axioms nativeActualAtlas_coverByBasicBelow
#print axioms NativeActualMarkedScalarBasis.ofPrincipalAtlas
end HigherReconstruction.D5ActualAffine
end
