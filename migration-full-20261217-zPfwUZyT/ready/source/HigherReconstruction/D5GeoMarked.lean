import HigherReconstruction.D5GeoStalk

/-!
# The marked Cartan map and the ordinary coordinates on the disk

The universal finite moment coefficients are evaluated at the very
same disk arc as the defining relation of the affine target.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Affine
open GenericDoubleRoot Weyl Singular
variable {K : Type*} [Field K]

abbrev Cartan (K : Type*) [Field K] := MvPolynomial (Fin 5) K

open MvPolynomial (X C)

def parameter (c : K) : Cartan K →+* Base K := MvPolynomial.eval₂Hom PowerSeries.C (diskArc c)

theorem parameter_X (c : K) (i : Fin 5) : parameter c (X i) = diskArc c i :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem parameter_C (c a : K) : parameter c (C a) = PowerSeries.C a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem unique_parameter (c : K) (u : Cartan K →+* Base K)
    (hc : ∀ a, u (C a) = PowerSeries.C a) (hx : ∀ i, u (X i) = diskArc c i) :
    u = parameter c :=
  MvPolynomial.ringHom_ext (fun a => (hc a).trans (parameter_C c a).symm)
    (fun i => (hx i).trans (parameter_X c i).symm)

def universalMoment : Vec (Cartan K) := momentE X

theorem on_moment (c : K) : parameter c ∘ universalMoment = momentE (diskArc c) := by
  rw [universalMoment,map_moment]
  exact congrArg momentE (funext (parameter_X c))

theorem on_equation (c : K) : familyH ((C.comp (parameter c)) ∘ X)
    (X Coord.x) (X .y) (X .z) = relation c := by
  have e : ((C.comp (parameter c)) ∘ X : Vec (Poly K)) = C ∘ diskArc c := by
    funext i
    exact congrArg C (parameter_X c i)
  rw [e];rfl

theorem completed_parameters [CharZero K] (c : K) (i : Fin 5) :
    morphism c (Ideal.Quotient.mk _ (C (parameter c (universalMoment i)))) =
      Ideal.Quotient.mk (Local.equation c) (momentE (surfaceArc c) i) := by
  rw [morphism_disk]
  apply congrArg (Ideal.Quotient.mk (Local.equation c))
  have e := congrFun (on_moment c) i
  change parameter c (universalMoment i) = _ at e
  rw [e]
  exact congrFun (Weyl.on_moment c) i

end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
