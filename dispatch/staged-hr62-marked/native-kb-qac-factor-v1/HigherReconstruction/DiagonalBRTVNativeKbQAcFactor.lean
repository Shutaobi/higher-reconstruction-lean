import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy
import HigherReconstruction.DiagonalBRTVFirstLocalizationCylinder

/-! Factor the actual first localization through the native bounded
homotopy category, without choosing a Yoneda model. The proof that
this functor inverts the images of quasi-isomorphisms is also under
the actual source quotient. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
open BoundedCoh (FirstDerived qAc qAc_inverts quasiIso)
universe u
variable {R : Type u} [CommRing R]

/-- The same qAc identifies the two ends by the actual bounded cylinder. -/
theorem qAc_eq_of_nativeHomotopy {A B : BoundedCoh R} {f g : A ⟶ B}
    (h : homotopyRel R f g) :
    (qAc R).map f = (qAc R).map g := by
  obtain ⟨H, hH⟩ := h
  exact FirstCylinder.qAc_identifies_homotopy (A:=A) (B:=B) f g H hH

def kbToDerived (R : Type u) [CommRing R] : Kbounded R ⥤ FirstDerived R :=
  CategoryTheory.Quotient.lift (homotopyRel R) (qAc R)
    (fun _ _ _ _ h => qAc_eq_of_nativeHomotopy h)

theorem chainToKb_kbToDerived (R : Type u) [CommRing R] :
    (chainToKb R) ⋙ (kbToDerived R) = qAc R :=
  CategoryTheory.Quotient.lift_spec (homotopyRel R) (qAc R)
    (fun _ _ _ _ h => qAc_eq_of_nativeHomotopy h)

theorem kbToDerived_on_chain {A B : BoundedCoh R} (f : A ⟶ B) :
    (kbToDerived R).map ((chainToKb R).map f) = (qAc R).map f :=
  CategoryTheory.Quotient.lift_map_functor_map (homotopyRel R) (qAc R)
    (fun _ _ _ _ h => qAc_eq_of_nativeHomotopy h) f

/-- The images of native weak equivalences in the homotopy category,
with the endpoint isomorphisms in the usual morphism-property image. -/
def Wb (R : Type u) [CommRing R] : MorphismProperty (Kbounded R) :=
  (quasiIso R).map (chainToKb R)

theorem kbToDerived_inverts (R : Type u) [CommRing R] :
    (Wb R).IsInvertedBy (kbToDerived R) := by
  rw [Wb, MorphismProperty.IsInvertedBy.map_iff, chainToKb_kbToDerived]
  exact qAc_inverts

#print axioms qAc_eq_of_nativeHomotopy
#print axioms chainToKb_kbToDerived
#print axioms kbToDerived_on_chain
#print axioms kbToDerived_inverts
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
