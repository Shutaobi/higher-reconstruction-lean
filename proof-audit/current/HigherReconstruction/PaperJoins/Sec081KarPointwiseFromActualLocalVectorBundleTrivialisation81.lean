import D5ActualAtlasFiniteIntersectionTFiniteProjective
import D5ActualChartFreeRetractLocalization

/-! A genuine finite locally free trivialisation yields the split local
section frames used by the old Kar source. For the inverse/local
projection, the restriction square is proved from the given coordinate
restriction square and inverse identities, not assumed separately. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} (T : X.Modules) (U : X.Opens) (n : ℕ)

structure NativeActualFiniteTrivialisation81 where
  coords (V : X.Opens) (hV : V ≤ U) :
    chartSections V T ≃ₗ[chartRing V] (Fin n → chartRing V)
  restriction {V W : X.Opens} (hVU : V ≤ U) (hWV : W ≤ V)
      (x : chartSections V T) (k : Fin n) :
    coords W (hWV.trans hVU) (nativeActualSectionsRestriction V W hWV T x) k =
      (X.presheaf.map (homOfLE hWV).op).hom (coords V hVU x k)

def nativeActualFreeRetractOfTrivialisation81
    (F : NativeActualFiniteTrivialisation81 T U n) :
    NativeActualChartFreeRetract T U (Fin n) where
  inclusion V hV := (F.coords V hV).toLinearMap
  projection V hV := (F.coords V hV).symm.toLinearMap
  split V hV x := (F.coords V hV).symm_apply_apply x
  readInclusion hVU hWV x k := F.restriction hVU hWV x k
  readProjection := by
    intro V W hVU hWV x
    apply (F.coords W (hWV.trans hVU)).injective
    funext k
    change
      F.coords W (hWV.trans hVU)
        (nativeActualSectionsRestriction V W hWV T ((F.coords V hVU).symm x)) k =
      F.coords W (hWV.trans hVU) ((F.coords W (hWV.trans hVU)).symm
        (fun k => (X.presheaf.map (homOfLE hWV).op).hom (x k))) k
    rw [F.restriction hVU hWV, (F.coords V hVU).apply_symm_apply,
      (F.coords W (hWV.trans hVU)).apply_symm_apply]

variable {T U}

theorem nativeActualPointwiseSplitOfLocallyFreeTrivialisations81
    (h : ∀ x : X, x ∈ U →
      ∃ (V : X.Opens), V ≤ U ∧ x ∈ V ∧
        ∃ n : ℕ, Nonempty (NativeActualFiniteTrivialisation81 T V n)) :
    NativeActualTPointwiseSplit T U := by
  intro x hx
  obtain ⟨V,hVU,hxV,m,⟨F⟩⟩ := h x hx
  exact ⟨V,hVU,hxV,m,⟨nativeActualFreeRetractOfTrivialisation81 T V m F⟩⟩

#print axioms nativeActualFreeRetractOfTrivialisation81
#print axioms nativeActualPointwiseSplitOfLocallyFreeTrivialisations81
end HigherReconstruction.D5ActualAffine
end
