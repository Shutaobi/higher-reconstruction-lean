import D5GeoKMNamedPrincipalLocalizationPushout
import D5GeoKMNamedAssociatedLocalizationEquiv
import D5GeoKMRawProjectiveMixedLocalizationSwitch

/-! An exact marked polynomial-coordinate normalization extends
to the principal open of the product of any chosen slots. This
does not invert a coefficient or a slot outside the chosen product. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch
open CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange

universe u
variable {A B : Type u} [CommRing A] [CommRing B]

def explicitCommRingIsoEquiv (e : CommRingCat.of A ≅ CommRingCat.of B) : A ≃+* B where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv := fun x => congrArg (fun q : CommRingCat.of A ⟶ CommRingCat.of A => q.hom x) e.hom_inv_id
  right_inv := fun x => congrArg (fun q : CommRingCat.of B ⟶ CommRingCat.of B => q.hom x) e.inv_hom_id
  map_mul' := e.hom.hom.map_mul
  map_add' := e.hom.hom.map_add

variable (r : Fin 4 → A) (e : A ≃+* MvPolynomial (Fin 4) B)
variable (h : ∀ j, e (r j) = MvPolynomial.X j)

def slotProduct (J : Finset (Fin 4)) : A := ∏ j ∈ J, r j

include h in
private theorem slotProduct_map (J : Finset (Fin 4)) :
    e (slotProduct r J) = denominator B J := by
  rw [slotProduct, denominator, map_prod]
  exact Finset.prod_congr rfl (fun j _ => h j)

include h in
private theorem slotProduct_associated (J : Finset (Fin 4)) :
    Associated (denominator B J) (e (slotProduct r J)) := by
  rw [slotProduct_map r e h]
  exact Associated.refl _

def slotProductLocalizationEquiv (J : Finset (Fin 4)) :
    Localization.Away (slotProduct r J) ≃+* Local B J :=
  associatedAwayAcross e (slotProduct r J) (denominator B J) (slotProduct_associated r e h J)

theorem slotProductLocalizationEquiv_read (J : Finset (Fin 4)) (a : A) :
    slotProductLocalizationEquiv r e h J (algebraMap A (Localization.Away (slotProduct r J)) a) =
      openRead B J (e a) :=
  associatedAwayAcross_read e (slotProduct r J) (denominator B J) (slotProduct_associated r e h J) a

#print axioms explicitCommRingIsoEquiv
#print axioms slotProductLocalizationEquiv
#print axioms slotProductLocalizationEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch
