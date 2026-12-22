import HigherReconstruction.DiagonalBRTVActualKoszulRestrictedRecover31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyCongruence31

/-! Restriction along the original π is fully faithful between the
actual finite R and K homotopy categories on the same ordinary
bounded complexes. This concerns exact strict arrows and their true
homotopies, not the derived localization's arbitrary denominators. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh CategoryTheory
open BoundedCoh.NativeHomotopy (Kbounded homotopyRel chainToKb chainToKb_map_eq_iff)
open KoszulBounded31 (NativeKoszulHomotopyCat31 nativeKoszulHomotopyProjection31 nativeKoszulHomotopy_eq_iff31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

def nativeKoszulRestrictionAfterKb31 : Kbounded R ⥤ NativeKoszulHomotopyCat31 F :=
  CategoryTheory.Quotient.lift (homotopyRel R)
    (nativeKoszulFunctor31 s ⋙ nativeKoszulHomotopyProjection31 F)
    (fun _ _ f g h => (nativeKoszulHomotopy_eq_iff31 _ _).mpr
      ((nativeKoszul_homotopy_on_restricted_iff31 s f g).mpr h))

theorem nativeKoszulRestrictionAfterKb_map31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (nativeKoszulRestrictionAfterKb31 s).map ((chainToKb R).map f) =
      (nativeKoszulHomotopyProjection31 F).map (nativeKoszulHom31 s f) := rfl

instance nativeKoszulRestrictionAfterKb_full31 : (nativeKoszulRestrictionAfterKb31 s).Full where
  map_surjective {X Y} a := by
    cases X with
    | mk A =>
      cases Y with
      | mk B =>
        let a' : (nativeKoszulHomotopyProjection31 F).obj (nativeKoszulObj31 s A) ⟶
            (nativeKoszulHomotopyProjection31 F).obj (nativeKoszulObj31 s B) := a
        obtain ⟨f,hf⟩ := (nativeKoszulHomotopyProjection31 F).map_surjective a'
        refine ⟨(chainToKb R).map (recoverNativeKoszulHom31 s f),?_⟩
        rw [nativeKoszulRestrictionAfterKb_map31,nativeKoszul_recovered_hom31]
        exact hf

instance nativeKoszulRestrictionAfterKb_faithful31 : (nativeKoszulRestrictionAfterKb31 s).Faithful where
  map_injective {X Y} := by
    cases X with
    | mk A =>
      cases Y with
      | mk B =>
        intro a b h
        obtain ⟨f,rfl⟩ := (chainToKb R).map_surjective a
        obtain ⟨g,rfl⟩ := (chainToKb R).map_surjective b
        apply (chainToKb_map_eq_iff f g).mpr
        apply (nativeKoszul_homotopy_on_restricted_iff31 s f g).mp
        apply (nativeKoszulHomotopy_eq_iff31 (nativeKoszulHom31 s f) (nativeKoszulHom31 s g)).mp
        exact h

#print axioms nativeKoszulRestrictionAfterKb_map31
#print axioms nativeKoszulRestrictionAfterKb_full31
#print axioms nativeKoszulRestrictionAfterKb_faithful31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
