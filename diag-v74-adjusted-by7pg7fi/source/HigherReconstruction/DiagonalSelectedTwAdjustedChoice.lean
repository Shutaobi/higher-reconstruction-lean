import HigherReconstruction.DiagonalSelectedTwRescaleEntry
import HigherReconstruction.MKOrigin
/-!
# On the original, fixed category: the adjusted comparison is redundant
PV on the adjusted presentation and the matching cone convention
remain explicit. No new functor on singularity models is selected.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Characteristic.K.HExt.Polar
open Periodic
open BRTV
set_option maxRecDepth 13000
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 190000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [DecidableEq I] [Fintype I] {E : Equation k I R}
  {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ)


variable [CharZero k] (M : Morse k) (root : HHPrimitive.Block.RootCondition k)
local notation "P₀" => Fibre.ofEquiv E.coords
local notation "P₁" => Source.presentation (E.split M) (E.chart M)

omit [IsLocalRing R] in
include root in
theorem lift_at : Nonempty (Ambient.Lift (P₀) (P₁)) :=
  Ambient.make (P₀) (P₁) root E.sing (E.split M).normalized.chart.h
    ((E.split M).preserves_nonzero (by
      rw [← E.moved M]
      intro eq
      exact E.nz ((E.move M).injective (eq.trans (map_zero (E.move M)).symm))))

def adjusted_change (pv : Koszul (P₁) p.singular)
    (sign : Y.B.ConeConvention) : p.Normalization M := by
  let r := (lift_at (E:=E) M root).some
  let hc := Singularity.FullSource.closed E.sing
  let O : Orlov (P₀) p.singular (ordinary E.F) :=
    ⟨fun a => (p.orlov.forward a).trans
      ((p.matrix.raw hc).symm.trans ((ordinary E.F).raw hc))⟩
  refine ⟨r.adjusted O E.nz,r.normalized O E.nz ?_,pv,sign⟩
  intro a Q
  obtain ⟨m⟩ := p.singular.coh.matching (X:=(P₀).cokernel Q.realize)
    (Y:=(P₀).entryCok (Z2.fold Q.realize)) ((P₀).isoCok Q.realize)
  have carried := (p.orlov.forward a).replete m (Table.Match.refl _ _) (p.coker a Q.realize)
  rw [← Q.left]
  exact ⟨_,carried,Q.realize,p.matrix.raw_at hc Q.realize,
    (ordinary E.F).raw_at hc Q.realize⟩

theorem unchanged (pv : Koszul (P₁) p.singular)
    (sign : Y.B.ConeConvention) :
    (p.normalized M (p.adjusted_change M root pv sign)).original.identify =
      Route.forward p.inclusion := p.normalized_same M (p.adjusted_change M root pv sign)

#print axioms lift_at
#print axioms adjusted_change
#print axioms unchanged
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
