import D5ActualAtlasChartOverlapTopRead
import D5ActualAtlasChartPrincipalEndGlueNatural
import D5ActualFiniteAtlasEndGlueUniversal
import D5ActualSectionsEndQCLocalization

/-! Degree-zero gluing using the two top readings on each actual
affine overlap. Their full original-sheaf agreement follows from the
true overlap's principal-locality of the same T. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules}

def nativeActualAtlasLocalEnd_restrict {U V : X.Opens} (h : V ≤ U) (p : AtlasLocalEnd T U) :
    AtlasLocalEnd T V where
  on W hW := p.on W (hW.trans h)
  natural W Z hz hW x := p.natural W Z hz (hW.trans h) x

structure NativeOriginalAtlasOverlapData (T : X.Modules) (U V : X.Opens) where
  ring : CommRingCat.{u}
  j : Spec ring ⟶ X
  immersion : IsOpenImmersion j
  range : letI := immersion
    j.opensRange = U ⊓ V
  locality : letI := immersion
    NativeOriginalChartSectionLocalizations j T

theorem NativeOriginalAtlasOverlapData.agreeFromTop {U V : X.Opens}
    (D : NativeOriginalAtlasOverlapData T U V) (p : AtlasLocalEnd T U) (q : AtlasLocalEnd T V)
    (same : p.on (U ⊓ V) inf_le_left = q.on (U ⊓ V) inf_le_right) :
    AtlasLocalEndsAgree p q := by
  letI : IsOpenImmersion D.j := D.immersion
  have hR : D.j.opensRange = U ⊓ V := D.range
  have l : D.j.opensRange ≤ U := hR.le.trans inf_le_left
  have r : D.j.opensRange ≤ V := hR.le.trans inf_le_right
  let pl := nativeActualAtlasLocalEnd_restrict l p
  let qr := nativeActualAtlasLocalEnd_restrict r q
  have ht : ∀ (pU : U ⊓ V ≤ U) (pV : U ⊓ V ≤ V),
      p.on (U ⊓ V) pU = q.on (U ⊓ V) pV := fun _ _ => same
  have hc : ∀ (pU : D.j.opensRange ≤ U) (pV : D.j.opensRange ≤ V),
      p.on D.j.opensRange pU = q.on D.j.opensRange pV :=
    hR.symm ▸ ht
  intro W hU hV
  have hw : W ≤ D.j.opensRange := (le_inf hU hV).trans hR.ge
  exact nativeActualAtlasLocalEnd_eq_of_chartTopRead D.j T pl qr
    D.locality.S D.locality.ringLoc D.locality.modLoc (hc l r) W hw

theorem nativeActualEndLocalization_reads_atlasLocalEnd
    (U W : X.Opens) (h : W ≤ U) (S : Submonoid (chartRing U))
    (ringLoc : NativeActualRingLocalizes U W h S)
    (modLoc : NativeActualModuleLocalizes U W h T S)
    (r : NativeActualEndLocalization U W h T S) (p : AtlasLocalEnd T U) :
    r.map (p.on U le_rfl) = p.on W h := by
  obtain ⟨_, _, unique⟩ := nativeActualSectionEnd_existsUnique_on_localizedOpen
    U W h T S ringLoc modLoc (p.on U le_rfl)
  exact (unique _ (r.reads _)).trans ((unique _ (fun x => p.natural U W h le_rfl x)).symm)

theorem nativeActualAtlasEnd_existsUnique_from_overlapTopReads
    {I : Type v} (U : I → X.Opens) (cover : (⨆ i, U i) = ⊤)
    (p : ∀ i, AtlasLocalEnd T (U i))
    (overlap : ∀ i j, NativeOriginalAtlasOverlapData T (U i) (U j))
    (same : ∀ i j, (p i).on (U i ⊓ U j) inf_le_left = (p j).on (U i ⊓ U j) inf_le_right) :
    ∃! f : T ⟶ T, ∀ (i : I) (W : X.Opens) (h : W ≤ U i) (x : chartSections W T),
      evalLinear W T f x = (p i).on W h x :=
  nativeActualAtlasEnd_existsUnique_sheafEnd U cover T p
    (fun i j => (overlap i j).agreeFromTop (p i) (p j) (same i j))

#print axioms nativeActualAtlasLocalEnd_restrict
#print axioms NativeOriginalAtlasOverlapData.agreeFromTop
#print axioms nativeActualEndLocalization_reads_atlasLocalEnd
#print axioms nativeActualAtlasEnd_existsUnique_from_overlapTopReads
end HigherReconstruction.D5ActualAffine
end
