import HigherReconstruction.FRChange
import HigherReconstruction.FRJets
import HigherReconstruction.D5GeoMarked

/-!
# Ordinary Karmazyn data specialize before passing to the closed moment relation
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



open scoped TensorProduct
open Algebra.TensorProduct
variable {C : Type u} [CommRing C] [Algebra R C]
    {b' : Weyl.Vec C} (hb : ∀ i, algebraMap R C (b i) = b' i)

theorem Presented.specialized (p : Presented D) : Presented (specialize hb D) where
  one := specialize_full hb p.one
  property := by
    intro T instT algT H h
    letI : Algebra R T := Algebra.compHom T (algebraMap R C)
    letI : IsScalarTower R C T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let u := p.lift (forget hb H) h
    have te (i : V) : extend (C:=C) u ((specialize hb D).E i) = H.E i :=
      (extend_one (C:=C) u (D.E i)).trans (p.lift_e (forget hb H) h i)
    have ta (a : Edge) : extend (C:=C) u ((specialize hb D).X a) = H.X a :=
      (extend_one (C:=C) u (D.X a)).trans (p.lift_a (forget hb H) h a)
    refine ⟨extend (C:=C) u,⟨te,ta⟩,?_⟩
    rintro g ⟨ge,ga⟩
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro r
      exact (g.commutes r).trans ((extend (C:=C) u).commutes r).symm
    · apply p.ext
      · intro i;exact (ge i).trans (te i).symm
      · intro a;exact (ga a).trans (ta a).symm

open Affine GenericDoubleRoot
variable {K : Type u} [Field K] [Algebra (Cartan K) (Base K)]
    {U : Type u} [Ring U] [Algebra (Cartan K) U]

/-- No independent equation or signed relabelling of simple roots is chosen. -/
theorem disk_parameters {c : K} (marked : algebraMap (Cartan K) (Base K) = parameter c)
    (i : V) : algebraMap (Cartan K) (Base K) (MvPolynomial.X i) = Weyl.diskArc c i := by
  rw [marked,parameter_X]

theorem disk_presented {c : K} (marked : algebraMap (Cartan K) (Base K) = parameter c)
    {dx : Diagram (MvPolynomial.X : Weyl.Vec (Cartan K)) U}
    (p : Presented dx) : Presented (specialize (disk_parameters marked) dx) :=
  p.specialized (disk_parameters marked)

#print axioms Presented.specialized
#print axioms disk_presented
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

