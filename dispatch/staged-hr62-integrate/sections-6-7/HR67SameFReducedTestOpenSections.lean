import HigherReconstruction.HR67SameFOriginalOpenChartToBase

/-! State reducedness of a test scheme by its actual open section
rings. Transfer it to global sections of an open subscheme using that
open immersion's iso to its actual range. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

def nativeSameFReducedTestOpenSections (Y : Scheme.{u}) : Prop :=
  ∀ U : Y.Opens, _root_.IsReduced (Γ(Y, U))

theorem nativeSameFReducedTestOpenSections_openSource_globalSections
    {Y Z : Scheme.{u}} (i : Y ⟶ Z) [IsOpenImmersion i]
    (h : nativeSameFReducedTestOpenSections Z) : _root_.IsReduced (Γ(Y, ⊤)) := by
  let U := i.opensRange
  let e : Y ≅ (U : Scheme) := i.isoOpensRange
  let E : Γ(Z, U) ≅ Γ(Y, ⊤) := U.topIso.symm ≪≫ asIso e.hom.appTop
  letI : _root_.IsReduced (Γ(Z, U)) := h U
  constructor
  intro x hx
  obtain ⟨n, hn⟩ := hx
  have hnil : IsNilpotent (E.inv.hom x) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
  have hz : E.inv.hom x = 0 := hnil.eq_zero
  have hread : E.hom.hom (E.inv.hom x) = x :=
    congrArg (fun k : Γ(Y, ⊤) ⟶ Γ(Y, ⊤) => k.hom x) E.inv_hom_id
  calc
    x = E.hom.hom (E.inv.hom x) := hread.symm
    _ = 0 := by rw [hz, map_zero]

#print axioms nativeSameFReducedTestOpenSections_openSource_globalSections
end HigherReconstruction.D5ActualAffine
end
