import HigherReconstruction.HHPeriodDGPair

/-!
# The intrinsic class and its denominators under an equivalence

The lower cutoff in each Hom test may depend on both objects. To lift
a denominator with an arbitrary source we first choose a representative
of that source, then compare the two cones by the triangle filling axiom.
No choice of image of the free generator is involved.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D W : Cat.{u} U}
  {f : O → U} {F : Functor C D f} {q : Functor C V id} {r : Functor D W id}
  {J : Functor V W f} {X Y Z : O} {T : U} {i : ℤ}

theorem intrinsic_thick (C : Cat.{u} O) : C.Thick C.Intrinsic where
  split u v e h := fun T => (C.bounded_target T).split u v e (h T)
  cone t h l := fun T => (C.bounded_target T).cone t (h T) (l T)

theorem Iso.intrinsic (e : C.Iso X Y 0) : C.Intrinsic X ↔ C.Intrinsic Y :=
  ⟨C.intrinsic_thick.split e.symm.grade e.symm.cog e.symm.left,
    C.intrinsic_thick.split e.grade e.cog e.left⟩

namespace Functor.Equivalence
variable (h : F.Equivalence)
include h

theorem lift_den (cones : C.Cones) (fill : D.Fill) (e : D.Iso (f Z) T 0)
    {s : D.Hom T (f X)} (d : D.Den D.Intrinsic s) :
    ∃ a : C.Hom Z X, C.Den C.Intrinsic a ∧ F.map a = D.mul e.hom s := by
  obtain ⟨Y,b,c,t,k⟩ := d
  obtain ⟨a,ha,u⟩ := F.full_at (h.1 Z X 0).surjective (D.mul_mem' e.grade t.ga (by omega))
  obtain ⟨P,l,m,p⟩ := cones a ha
  have eq : D.mul (F.map a) (Iso.refl D (f X)).hom = D.mul e.hom s := (D.mul_one _).trans u
  obtain ⟨z⟩ := D.cone_iso fill (F.tri p) t e (Iso.refl D (f X)) eq
  exact ⟨a,⟨P,l,m,p,(h.intrinsic_iff P).mpr (z.intrinsic.mpr k)⟩,u⟩

end Functor.Equivalence
end Cat

end HigherReconstruction.Periodic
