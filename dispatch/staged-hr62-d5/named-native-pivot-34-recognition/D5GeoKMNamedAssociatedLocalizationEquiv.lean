import Mathlib.RingTheory.Localization.Away.Basic

/-! Transport a principal localization by a ring equivalence when
the marked image is associated to the actual target mark. Each leg
reads the corresponding unlocalized element. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable {R S : Type u} [CommRing R] [CommRing S]
variable (e : R ≃+* S) (x : R) (y : S)

def associatedAwayAcross (h : Associated y (e x)) : Localization.Away x ≃+* Localization.Away y := by
  letI : IsLocalization.Away (e x) (Localization.Away y) := IsLocalization.Away.of_associated h
  exact IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers x)
    (T := Submonoid.powers (e x)) (Localization.Away x) (Localization.Away y) e
    (Submonoid.map_powers _ _)

variable (h : Associated y (e x))

theorem associatedAwayAcross_read (a : R) :
    associatedAwayAcross e x y h (algebraMap R (Localization.Away x) a) =
      algebraMap S (Localization.Away y) (e a) := by
  letI : IsLocalization.Away (e x) (Localization.Away y) := IsLocalization.Away.of_associated h
  exact IsLocalization.ringEquivOfRingEquiv_eq (M := Submonoid.powers x)
    (T := Submonoid.powers (e x)) (S := Localization.Away x) (Q := Localization.Away y) (j := e)
    (Submonoid.map_powers _ _) a

theorem associatedAwayAcross_reverse_read (b : S) :
    (associatedAwayAcross e x y h).symm (algebraMap S (Localization.Away y) b) =
      algebraMap R (Localization.Away x) (e.symm b) :=
  (RingEquiv.symm_apply_eq _).2
    ((associatedAwayAcross_read e x y h (e.symm b)).trans
      (congrArg (algebraMap S (Localization.Away y)) (e.apply_symm_apply b))).symm

#print axioms associatedAwayAcross_read
#print axioms associatedAwayAcross_reverse_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
