import D5GeoKMWireSideBaseChange

/-! Changing the original chart to a separately named side with equal
four transported coefficients. Construct the map before plugging in a
concrete ring, so a dependent cast of quotient carriers is unnecessary. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.WireSideBaseChange
open CategoryTheory CategoryTheory.Limits
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
variable (d : Side R) (f : R →+* S) (e : Side S)

private theorem matchingSide_relA (h : mapSide d f = e) :
    ((sideBase e).comp f) d.a - coord e * ((sideBase e).comp f) d.b = 0 := by
  have ha : f d.a = e.a := congrArg Side.a h
  have hb : f d.b = e.b := congrArg Side.b h
  change sideBase e (f d.a) - coord e * sideBase e (f d.b) = 0
  rw [ha, hb]
  exact chart_side_relA e

private theorem matchingSide_relD (h : mapSide d f = e) :
    coord e * ((sideBase e).comp f) d.c + ((sideBase e).comp f) d.e = 0 := by
  have hc : f d.c = e.c := congrArg Side.c h
  have he : f d.e = e.e := congrArg Side.e h
  change coord e * sideBase e (f d.c) + sideBase e (f d.e) = 0
  rw [hc, he]
  exact chart_side_relD e

def sideChangeToMatching (h : mapSide d f = e) : Chart d →+* Chart e :=
  sideLift d ((sideBase e).comp f) (coord e) (matchingSide_relA d f e h) (matchingSide_relD d f e h)

variable (h : mapSide d f = e)

theorem sideChangeToMatching_C (a : R) :
    sideChangeToMatching d f e h (sideBase d a) = sideBase e (f a) :=
  sideLift_C d _ _ _ _ a

theorem sideChangeToMatching_X : sideChangeToMatching d f e h (coord d) = coord e :=
  sideLift_X d _ _ _ _

theorem sideChangeToMatching_isPushout :
    IsPushout (CommRingCat.ofHom (sideBase d)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (sideChangeToMatching d f e h)) (CommRingCat.ofHom (sideBase e)) := by
  subst e
  have hmaps : sideChangeToMatching d f (mapSide d f) rfl = sideChange d f := by
    apply side_hom_ext d
    · intro a
      exact (sideChangeToMatching_C d f _ rfl a).trans (sideChange_C d f a).symm
    · exact (sideChangeToMatching_X d f _ rfl).trans (sideChange_X d f).symm
  rw [hmaps]
  exact sideChange_isPushout d f

#print axioms sideChangeToMatching_C
#print axioms sideChangeToMatching_X
#print axioms sideChangeToMatching_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.WireSideBaseChange
