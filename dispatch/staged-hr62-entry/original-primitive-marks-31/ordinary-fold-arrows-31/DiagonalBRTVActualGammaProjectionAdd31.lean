import HigherReconstruction.DiagonalBRTVActualGammaProjectionCoherence31

/-! Both actual original projection maps on each Hom are additive.
For Γ this is derived from the already supplied ExactImage.map and
the actual cohomology equivalence, not from any unprovided k-linearity. -/
noncomputable section

namespace HigherReconstruction.FiniteQuotient.ExactImage
open CategoryTheory PointRecovery.Morita
open Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Periodic (Cat)
universe u
variable {k R : Type u} [Field k] [CommRing R]
variable {Y : Cat.World.{u,u+1} k}
variable {Γ : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
variable (J : ExactImage R Y.G Γ)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def originalGammaHZeroAdd31 (M N : OriginalCohCat31 R) :
    (M.coh.M →ₗ[R] N.coh.M) →+ Y.enhancement.dg.Hom (Γ M.coh.M) (Γ N.coh.M) 0 where
  toFun f := J.originalGammaHZeroClass31 (M:=M) (N:=N) f
  map_zero' := by
    let E := Y.B.zeroClass (Γ M.coh.M) (Γ N.coh.M)
    change E.symm ⟨J.map (0 : M.coh.M →ₗ[R] N.coh.M),J.grade (0 : M.coh.M →ₗ[R] N.coh.M)⟩ = 0
    exact (congrArg E.symm (Subtype.ext (map_zero (J.map (X:=M.coh.M) (Y:=N.coh.M))))).trans
      (map_zero E.symm)
  map_add' f g := by
    let E := Y.B.zeroClass (Γ M.coh.M) (Γ N.coh.M)
    change E.symm ⟨J.map (f+g),J.grade (f+g)⟩ =
      E.symm ⟨J.map f,J.grade f⟩ + E.symm ⟨J.map g,J.grade g⟩
    rw [← map_add]
    exact congrArg E.symm (Subtype.ext (map_add (J.map (X:=M.coh.M) (Y:=N.coh.M)) f g))

#print axioms originalGammaHZeroAdd31
end HigherReconstruction.FiniteQuotient.ExactImage

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I]
  {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (J : ExactImage R Y.G Γ)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def originalGammaInSingAdd31 (M N : OriginalCohCat31 R) :
    (M.coh.M →ₗ[R] N.coh.M) →+ p.singular.model.dg.Hom
      (p.includeΓ.obj (Γ M.coh.M)) (p.includeΓ.obj (Γ N.coh.M)) 0 :=
  ((p.includeΓ.mapH (Γ M.coh.M) (Γ N.coh.M)).toLinearMap.toAddMonoidHom).comp
    (J.originalGammaHZeroAdd31 M N)

theorem originalGammaInSingAdd31_read {M N : OriginalCohCat31 R} (f : M.coh.M →ₗ[R] N.coh.M) :
    p.originalGammaInSingAdd31 J M N f = (p.originalGammaInSing31 J).map (X:=M) (Y:=N) f := rfl

#print axioms originalGammaInSingAdd31
#print axioms originalGammaInSingAdd31_read
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
