import HigherReconstruction.D5GeoJetLocal
import HigherReconstruction.D5GeoClosedPoint

/-!
# Identification of the completed stalk, not just the affine completion

The denominators are exactly the elements nonzero at the closed point;
their images are units because their constant coefficients are nonzero.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Affine
open GenericDoubleRoot Weyl Singular
variable {K : Type*} [Field K]

variable [CharZero K] (c : K)

def denominators : Submonoid (Surface c) :=
  letI := closed_maximal c
  (closed c).primeCompl

abbrev Stalk := _root_.Localization (M:=Surface c) (denominators c)
def atOrigin : Ideal (Stalk c) := (closed c).map (algebraMap (Surface c) (Stalk c))

theorem unit_germ {x : Local.BaseRing c} (h : residue c x ≠ 0) : IsUnit x := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)).map
    (Ideal.Quotient.mk (Local.equation c))

theorem invert (s : denominators c) : IsUnit (morphism c s) := by
  have h : (s:Surface c) ∉ closed c := s.property
  rw [residue_closed,RingHom.mem_ker,RingHom.comp_apply] at h
  exact unit_germ c h

def stalkMap : Stalk c →+* Local.BaseRing c := IsLocalization.lift (M:=denominators c) (g:=morphism c) (invert c)

theorem stalkMap_apply (a : Surface c) :
    stalkMap c (algebraMap _ _ a) = morphism c a := IsLocalization.lift_eq (M:=denominators c) (g:=morphism c) (invert c) a

scoped instance stalkAlgebra : Algebra (Stalk c) (Local.BaseRing c) := (stalkMap c).toAlgebra

theorem stalk_recognized : Jets.Recognizes (atOrigin c) (maximal c)
    (algebraMap (Stalk c) (Local.BaseRing c)) :=
  Jets.localize (P:=denominators c) (recognized c) (stalkMap c) (stalkMap_apply c)

def stalkCompletion : AdicCompletion (atOrigin c) (Stalk c) ≃ₐ[Stalk c] Local.BaseRing c :=
  letI := complete_germ c
  (stalk_recognized c).equivalence

theorem stalkCompletion_apply (a : Surface c) :
    stalkCompletion c (algebraMap _ _ (algebraMap (Surface c) (Stalk c) a)) = morphism c a :=
  ((stalkCompletion c).commutes _).trans (stalkMap_apply c a)

theorem stalkCompletion_coord (i : V) :
    stalkCompletion c (algebraMap _ _ (algebraMap (Surface c) (Stalk c)
      (Ideal.Quotient.mk (equation c) (coord i)))) = Ideal.Quotient.mk (Local.equation c) (MvPowerSeries.X i) :=
  (stalkCompletion_apply c _).trans (morphism_coordinate c i)

end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
