import HigherReconstruction.MZSelected

/-! On the SAME split generator. The equivalences and their inverses are
Corner.evalHom (PeifferCornerEval), not new choices. Only postcomposition
and the morphism square for the genuine right modules are new here. -/
noncomputable section
set_option autoImplicit false

namespace HigherReconstruction.FiniteQuotient.Corner
universe u
variable {R : Type u} [CommRing R]
  {N P : Type u} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
attribute [local instance] homRight homTower

/-- Right End(V)-linearity is precomposition on both sides. -/
def originalRightPost22 (V : Type u) [AddCommGroup V] [Module R V] (g : N →ₗ[R] P) :
    (V →ₗ[R] N) →ₗ[(Module.End R V)ᵐᵒᵖ] (V →ₗ[R] P) where
  toFun f := g.comp f
  map_add' f h := LinearMap.ext fun v => g.map_add (f v) (h v)
  map_smul' _ _ := LinearMap.ext fun _ => rfl

variable {V : Type u} [AddCommGroup V] [Module R V] (C : Corner R V)

/-- Evaluation at the ORIGINAL free vector is natural for every actual module arrow. -/
theorem originalRightCutPost22 (g : N →ₗ[R] P) :
    (C.evalHom P).toLinearMap.comp (C.cutMap (originalRightPost22 V g)) =
      g.comp (C.evalHom N).toLinearMap :=
  LinearMap.ext fun _ => rfl

/-- Going back by the selected inverse gives the very original arrow. -/
theorem originalRightCutReturns22 (g : N →ₗ[R] P) :
    ((C.evalHom P).toLinearMap.comp (C.cutMap (originalRightPost22 V g))).comp
        (C.evalHom N).symm.toLinearMap = g := by
  apply LinearMap.ext
  intro n
  change g (C.evalHom N ((C.evalHom N).symm n)) = g n
  rw [LinearEquiv.apply_symm_apply]
end HigherReconstruction.FiniteQuotient.Corner

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite
open HigherReconstruction.FiniteQuotient
open HigherReconstruction.FiniteQuotient.Standard
open HigherReconstruction.Periodic
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.ResidueDual.Node.Chart
open HigherReconstruction.Characteristic.K.HExt.Polar
attribute [local instance] Corner.homRight Corner.homTower
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 150000

variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [CharZero k] [Fintype I] [DecidableEq I]
  [IsLocalRing R] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}

/-- Apply the site's own image to the right-cut arrow after returning
to the two original finite modules. In particular g can be the original
BRTV.Fibre.comparison, NOT an isomorphism invented between two objects. -/
theorem originalRightCutInSameImage22 (a : BoothSite E M K m) (N P : BRTV.Coh R)
    (g : N.M →ₗ[R] P.M) :
    a.image.map
      ((((C R M).evalHom P.M).toLinearMap.comp
        ((C R M).cutMap (Corner.originalRightPost22 (R × M) g))).comp
          ((C R M).evalHom N.M).symm.toLinearMap) =
      a.image.map g := by
  rw [Corner.originalRightCutReturns22 (C R M) g]

end HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite

#print axioms HigherReconstruction.FiniteQuotient.Corner.originalRightPost22
#print axioms HigherReconstruction.FiniteQuotient.Corner.originalRightCutPost22
#print axioms HigherReconstruction.FiniteQuotient.Corner.originalRightCutReturns22
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.BoothSite.originalRightCutInSameImage22
end
