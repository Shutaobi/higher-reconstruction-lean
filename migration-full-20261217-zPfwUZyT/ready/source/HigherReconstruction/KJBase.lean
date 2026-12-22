import HigherReconstruction.KIBRTV
import HigherReconstruction.JHBase
import HigherReconstruction.DiagonalBRTVMarked

/-! The spectral and module presentations use the identical four-coordinate fibre and the identical cokernel action. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open D5Contact.Formal.Geometry Fibre.MF ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar
open Periodic DiagonalRight
set_option maxRecDepth 13000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  (E : Equation k I R)
local notation "S₄" => MvPowerSeries I k
local notation "P₀" => BRTV.Fibre.ofEquiv E.coords
theorem same_π : (P₀).π = π E := rfl

theorem same_module (U : Probe S₄ (AddMonoidAlgebra.single 1 E.F)) :
    letI := ambientAlgebra E
    ProbeModel.modR (hyp E) U = ((P₀).cokernel U).mod := by
  letI := ambientAlgebra E
  rfl

variable [DecidableEq I] [Fintype I]
  (Y : Cat.World.{0,1} k)
  (Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O)

/-- The choice of a presentation of the completed singularity category.
A module in the selected raw enhancement is sent to its quotient
image. Cokernel is an independent property of the Orlov comparison. -/
structure Models where
  singular : BRTV.Singularity k R
  matrix : BRTV.Matrices E.F
  includeΓ : Y.enhancement.dg.Embedding singular.model.dg
  module : ∀ N : BRTV.Coh R, Nonempty
    (singular.model.dg.Match (includeΓ.obj (Γ N.M)) (singular.coh.atModule N))
  orlov : BRTV.Orlov P₀ singular matrix
  coker : orlov.Coker

namespace Models
variable {E Y Γ} (p : Models E Y Γ)

def source :
    letI := ambientAlgebra E
    ProbeModel.Orlov (hyp E) Y Γ := by
  letI := ambientAlgebra E
  exact {
    matrix := p.matrix.model
    singular := p.singular.model
    start := p.matrix.includeFree
    finish := p.includeΓ
    compare := (Route.identityLeg p.singular.model).trans (p.orlov.forward (BRTV.affine E.nz))
    cokernel := fun U =>
      ⟨_,p.module ((P₀).cokernel U),p.coker (BRTV.affine E.nz) U⟩ }

#print axioms source
end Models
#print axioms same_π
#print axioms same_module

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
