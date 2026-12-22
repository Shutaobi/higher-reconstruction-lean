import HigherReconstruction.HGDepth

/-!
# Lifting the actual endomorphisms of a semilinear quotient, as ring-compatible maps
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



variable {S T : Type u} [CommRing S] [AddCommGroup T] [Module S T]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]
    {x y t : R}

theorem end_lift (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R)
    (hm : Weak M [t,y,x]) (hom : Weak (Module.End R (R × M)) [t,y,x])
    (nx : NullPower M t x) (ny : NullPower M t y)
    {f : R →+* S} (q : M →ₛₗ[f] T) (surj : Function.Surjective q)
    (ker : ∀ a, q a = 0 ↔ ∃ b, t • b = a)
    (b : Module.End S T) : ∃ a : Module.End R M, ∀ m, q (a m)=b (q m) := by
  letI : Module R T := Module.compHom T f
  let u : M →ₗ[R] T := {
    toFun := q
    map_add' := map_add q
    map_smul' := fun r m => map_smulₛₗ q r m }
  let v : M →ₗ[R] T := {
    toFun m := b (q m)
    map_add' := fun m n => by rw [map_add,map_add]
    map_smul' := fun r m => by rw [map_smulₛₗ,map_smul];rfl }
  exact lift_original (q:=u) ⟨surj,ker⟩ hx hy hm (snd_depth hom) nx ny v

#print axioms end_lift

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

