import D5ActualBundleTransportRoundtripIso

/-! The round-trip isomorphisms are natural in the actual
original module. Both compositions are the ordinary restriction
to the same double inverse open, with the same module morphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X Y : Scheme.{u}}

theorem nativeActualBundleTransportRoundtripArrow_natural (ε : X ≅ Y)
    {M N : Y.Modules} (f : M ⟶ N) :
    f ≫ nativeActualBundleTransportRoundtripArrow ε N =
      nativeActualBundleTransportRoundtripArrow ε M ≫
        ((nativeActualBundleTransportAlongIso ε) ⋙ (nativeActualBundleTransportAlongIso ε.symm)).map f := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro z
  let W := ε.inv ⁻¹ᵁ (ε.hom ⁻¹ᵁ V.unop)
  let a : V ⟶ op W := (homOfLE (le_of_eq (nativeActualIso_doublePreimage ε V.unop))).op
  change N.val.presheaf.map a (f.val.app V z) =
    f.val.app (op W) (M.val.presheaf.map a z)
  exact (PresheafOfModules.naturality_apply f.val a z).symm

def nativeActualBundleTransportRoundtripNatIso (ε : X ≅ Y) :
    𝟭 Y.Modules ≅ (nativeActualBundleTransportAlongIso ε) ⋙ (nativeActualBundleTransportAlongIso ε.symm) :=
  NatIso.ofComponents (nativeActualBundleTransportRoundtripIso ε)
    (fun {M N} (f : M ⟶ N) => by
      change f ≫ nativeActualBundleTransportRoundtripArrow ε N =
        nativeActualBundleTransportRoundtripArrow ε M ≫
          ((nativeActualBundleTransportAlongIso ε) ⋙ (nativeActualBundleTransportAlongIso ε.symm)).map f
      exact nativeActualBundleTransportRoundtripArrow_natural ε f)

#print axioms nativeActualBundleTransportRoundtripArrow_natural
#print axioms nativeActualBundleTransportRoundtripNatIso
end HigherReconstruction.D5ActualAffine
end
