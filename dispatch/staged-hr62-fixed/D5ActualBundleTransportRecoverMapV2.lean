import D5ActualBundleTransportSectionLinearCongr
import D5ActualBundleTransportRecoverOn
import D5ActualBundleTransportFaithful

/-! Recover an original sheaf morphism on every actual open of Y
from an actual morphism of the transported sheaves on X, by the
two inverse opens of the fixed scheme isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} (ε : X ≅ Y) {M N : Y.Modules}
variable (f : (nativeActualBundleTransportAlongIso ε).obj M ⟶ (nativeActualBundleTransportAlongIso ε).obj N)

def nativeActualBundleTransportRecoverMap : M ⟶ N := by
  let K (W : Y.Opens) := ε.hom ⁻¹ᵁ W
  let L (W : Y.Opens) := nativeActualSectionLinear_openCongr (nativeActualIso_doublePreimage ε W)
    (nativeActualTransportRecoverOn ε f (K W))
  refine ⟨{ app := fun W => ModuleCat.ofHom (L W.unop), naturality := ?_ }⟩
  intro V W a
  ext x
  let h : W.unop ≤ V.unop := leOfHom a.unop
  have arrow : a = (homOfLE h).op := Subsingleton.elim _ _
  rw [arrow]
  change L W.unop (nativeActualSectionsRestriction V.unop W.unop h M x) =
    nativeActualSectionsRestriction V.unop W.unop h N (L V.unop x)
  let h₀ : K W.unop ≤ K V.unop := fun _ hx => h hx
  let h₁ : ε.inv ⁻¹ᵁ (K W.unop) ≤ ε.inv ⁻¹ᵁ (K V.unop) := fun _ hx => h₀ hx
  exact nativeActualSectionLinear_openCongr_natural
    (nativeActualIso_doublePreimage ε V.unop) (nativeActualIso_doublePreimage ε W.unop)
    h₁ h (nativeActualTransportRecoverOn ε f (K V.unop))
    (nativeActualTransportRecoverOn ε f (K W.unop))
    (nativeActualTransportRecoverOn_natural ε f h₀ h₁) x

theorem nativeActualBundleTransportRecoverMap_reads
    (W : Y.Opens) (x : chartSections W M) :
    (nativeActualBundleTransportRecoverMap ε f).val.app (op W) x =
      nativeActualSectionLinear_openCongr (nativeActualIso_doublePreimage ε W)
        (nativeActualTransportRecoverOn ε f (ε.hom ⁻¹ᵁ W)) x := rfl

theorem nativeActualTransportRecoverOn_openCongr {V W : X.Opens}
    (h : V = W) (asInv : ε.inv ⁻¹ᵁ V = ε.inv ⁻¹ᵁ W) :
    nativeActualSectionLinear_openCongr asInv (nativeActualTransportRecoverOn ε f V) =
      nativeActualTransportRecoverOn ε f W := by
  subst W
  rfl

theorem nativeActualBundleTransportRecoverMap_maps_back :
    (nativeActualBundleTransportAlongIso ε).map (nativeActualBundleTransportRecoverMap ε f) = f := by
  apply SheafOfModules.hom_ext
  ext W x
  rw [nativeActualTransportMap_reads_section ε (nativeActualBundleTransportRecoverMap ε f) W.unop,
    nativeActualBundleTransportRecoverMap_reads ε f]
  have sameOpen : ε.hom ⁻¹ᵁ (ε.inv ⁻¹ᵁ W.unop) = W.unop :=
    nativeActualIso_doublePreimage ε.symm W.unop
  rw [nativeActualTransportRecoverOn_openCongr ε f sameOpen]
  exact nativeActualTransportRecoverOn_reads ε f W.unop x

#print axioms nativeActualBundleTransportRecoverMap
#print axioms nativeActualBundleTransportRecoverMap_reads
#print axioms nativeActualTransportRecoverOn_openCongr
#print axioms nativeActualBundleTransportRecoverMap_maps_back
end HigherReconstruction.D5ActualAffine
end
