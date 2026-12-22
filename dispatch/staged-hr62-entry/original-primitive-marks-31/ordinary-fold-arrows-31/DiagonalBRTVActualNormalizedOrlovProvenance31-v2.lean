import HigherReconstruction.MSLeg

/-! Provenance of the normalized Orlov comparison of the original
selected model. The innermost term is the user/model-supplied
Normalization.comparison, not the unrelated unnormalized p.orlov.
All equations below are definitional, independent of the later
H⁰ and named-external comparison bindings. -/
noncomputable section

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar
open Periodic
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I] [CharZero k] [IsLocalRing R]
  {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (m : Morse k) (t : p.Normalization m)

theorem normalized_orlov_forward31 (a : BRTV.Affine (E.split m).normalized.potential) :
    (p.normalized m t).orlov.forward a = t.comparison.forward a := rfl

theorem normalized_orlov_regular31 :
    (p.normalized m t).orlov.forward (BRTV.Source.regular_fibre (E.split m) (E.split_nz m)) =
      t.comparison.forward (BRTV.Source.regular_fibre (E.split m) (E.split_nz m)) := rfl

#print axioms normalized_orlov_forward31
#print axioms normalized_orlov_regular31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar
open Periodic
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}

theorem Common.marked_orlov_regular31 (s : Common E M K m) :
    s.marked.orlov.forward (BRTV.Source.regular_fibre (E.split m) (E.split_nz m)) =
      s.norm.comparison.forward (BRTV.Source.regular_fibre (E.split m) (E.split_nz m)) := rfl

theorem Original.marked_orlov_regular31 (a : Original E M K m) :
    a.common.marked.orlov.forward (BRTV.Source.regular_fibre (E.split m) (E.split_nz m)) =
      a.normalization.comparison.forward (BRTV.Source.regular_fibre (E.split m) (E.split_nz m)) := rfl

#print axioms Common.marked_orlov_regular31
#print axioms Original.marked_orlov_regular31
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
