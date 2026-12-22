import HigherReconstruction.HR67NativeStructureDirectImageFactorComposition
import HigherReconstruction.HR67SameFFiniteStructureCechSheafPairFaces

/-! The ordinary restriction product for subset incidences on the
literal Fin cover. These are the same direct-image modules that
already occur at singleton and pair slots. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable (X : Scheme.{u}) [CompactSpace X]

abbrev nativeSameFFiniteCechStructureSlotOpen (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    X.Opens :=
  nativeAtlasFiniteIntersection (nativeSameFFiniteAffineOpen X) s

abbrev nativeSameFFiniteCechStructureSlot (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    X.Modules :=
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  nativeActualModuleDirectImage U.ι (nativeStructureModule (U : Scheme))

variable {s t v : Finset (Fin (nativeSameFFiniteAffineSize X))}

def nativeSameFFiniteCechStructureSlotRestriction (a : s ⊆ t) :
    nativeSameFFiniteCechStructureSlot X s ⟶ nativeSameFFiniteCechStructureSlot X t :=
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  nativeActualStructureDirectImageFactorMap U.ι (X.homOfLE h) V.ι (Scheme.homOfLE_ι X h)

theorem nativeSameFFiniteCechStructureSlotRestriction_comp (a : s ⊆ t) (b : t ⊆ v) :
    nativeSameFFiniteCechStructureSlotRestriction X a ≫
        nativeSameFFiniteCechStructureSlotRestriction X b =
      nativeSameFFiniteCechStructureSlotRestriction X (a.trans b) := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let W := nativeSameFFiniteCechStructureSlotOpen X v
  let h₁ : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  let h₂ : W ≤ V := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) b
  let g := U.ι
  let p := X.homOfLE h₁
  let q := X.homOfLE h₂
  have e₁ : p ≫ g = V.ι := Scheme.homOfLE_ι X h₁
  have e₂ : q ≫ V.ι = W.ι := Scheme.homOfLE_ι X h₂
  have e : (q ≫ p) ≫ g = W.ι :=
    (Category.assoc q p g).trans ((congrArg (fun f => q ≫ f) e₁).trans e₂)
  have epath : q ≫ p = X.homOfLE (h₂.trans h₁) := Scheme.homOfLE_homOfLE X h₂ h₁
  have agree (f : (W : Scheme) ⟶ U) (eh : f ≫ g = W.ι)
      (hf : f = X.homOfLE (h₂.trans h₁)) :
      nativeActualStructureDirectImageFactorMap g f W.ι eh =
        nativeSameFFiniteCechStructureSlotRestriction X (a.trans b) := by
    subst f
    rfl
  change nativeActualStructureDirectImageFactorMap g p V.ι e₁ ≫
      nativeActualStructureDirectImageFactorMap V.ι q W.ι e₂ =
    nativeSameFFiniteCechStructureSlotRestriction X (a.trans b)
  exact (nativeActualStructureDirectImageFactorMap_comp g p q V.ι W.ι e₁ e₂ e).trans
    (agree (q ≫ p) e epath)

theorem nativeSameFFiniteCechStructureSlotRestriction_changeSource (e : s = t) (a : t ⊆ v) :
    eqToHom (congrArg (nativeSameFFiniteCechStructureSlot X) e) ≫
        nativeSameFFiniteCechStructureSlotRestriction X a =
      nativeSameFFiniteCechStructureSlotRestriction X (e.symm ▸ a) := by
  subst t
  simp

#print axioms nativeSameFFiniteCechStructureSlotRestriction_comp
#print axioms nativeSameFFiniteCechStructureSlotRestriction_changeSource
end HigherReconstruction.D5ActualAffine
end
