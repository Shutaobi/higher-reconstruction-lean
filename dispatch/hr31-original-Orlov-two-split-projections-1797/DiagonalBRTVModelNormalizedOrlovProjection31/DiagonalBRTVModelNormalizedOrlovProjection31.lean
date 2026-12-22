import HigherReconstruction.MKOrigin

/-! Innermost projection of the actual normalized fixture. No call to
the larger Common/Original declarations or to the dg comparison. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar
open Periodic
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I] [IsLocalRing R] [CharZero k]
  {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (m : Morse k) (t : p.Normalization m)

theorem normalized_orlov_projection31 :
    (p.normalized m t).orlov = t.comparison := rfl

#print axioms normalized_orlov_projection31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
