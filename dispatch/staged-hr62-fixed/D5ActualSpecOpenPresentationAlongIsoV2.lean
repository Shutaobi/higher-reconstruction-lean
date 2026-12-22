import D5ActualSpecOpenPresentation

/-! Move a genuine Spec-open presentation along the specified
scheme isomorphism, preserving its affine ring and proving the
exact inverse-preimage range, rather than a same-size new open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}} {W : X.Opens}

def NativeActualSpecOpenPresentation.alongIso
    (P : NativeActualSpecOpenPresentation W) (ε : X ≅ Y) :
    NativeActualSpecOpenPresentation (ε.inv ⁻¹ᵁ W) := by
  letI : IsOpenImmersion P.incl := P.isOpen
  refine ⟨P.A, P.incl ≫ ε.hom, inferInstance, ?_⟩
  have cancelX (x : X) : ε.inv.base (ε.hom.base x) = x := by
    have h := congrArg (fun f : X ⟶ X => f.base x) ε.hom_inv_id
    change (ε.hom ≫ ε.inv).base x = x at h
    rw [Scheme.comp_base_apply] at h
    exact h
  have cancelY (y : Y) : ε.hom.base (ε.inv.base y) = y := by
    have h := congrArg (fun f : Y ⟶ Y => f.base y) ε.inv_hom_id
    change (ε.inv ≫ ε.hom).base y = y at h
    rw [Scheme.comp_base_apply] at h
    exact h
  ext y
  constructor
  · rintro ⟨x, hx⟩
    rw [Scheme.comp_base_apply] at hx
    change ε.inv.base y ∈ W
    rw [← hx, cancelX]
    change P.incl.base x ∈ W.carrier
    rw [← P.range]
    exact ⟨x, rfl⟩
  · intro hy
    have hy' : ε.inv.base y ∈ W.carrier := hy
    rw [← P.range] at hy'
    obtain ⟨x, hx⟩ := hy'
    exact ⟨x, (congrArg (fun z : X => ε.hom.base z) hx).trans (cancelY y)⟩

#print axioms NativeActualSpecOpenPresentation.alongIso
end HigherReconstruction.D5ActualAffine
end
