import HigherReconstruction.D5GeoJetCounter
import HigherReconstruction.PeifferCountFramesPath
/-! The actual Spec comparison on one retained three-variable packet.
Unlike the arbitrary-dimension descent, only the scalar equality would
have to survive through the auxiliary overfield in this use. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open ResidueDual.Node.Chart Moment.Transfer Characteristic.K.HExt.Polar
open ContactDescent
attribute [local instance] local_ring noeth four
variable {k : Type} [Field k] [CharZero k] {c d : k} (M : Morse k)
    {F : Type} [Field F]
set_option maxHeartbeats 2100000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 210000

open ContactDescent.Small ContactDescent.Small.Bridge
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
universe w z
variable [CharZero F]

theorem jet_keller (A₁ : Type w) (A₂ : Type z) [Field A₁] [Field A₂]
    (ext : Universal k F) (roots : HHPrimitive.Block.RootCondition F)
    (ex : Kadeishvili.{0,0} k) (step : Crossing.{0,0} k)
    (cmp : Uniqueness.{0,0} F)
    (r : OddRead c d M) (ne : c ≠ d) :
    let A := residual c M
    let B := residual d M
    ∃ L : Subfield k, Countable L ∧ ∃ (ι : L →+* F)
        (U : Packet L A.residual B.residual true (Coord A.residual true)),
      U.Valid ∧
      MvPowerSeries.map L.subtype U.left.f = A.h ∧
      ContactDescent.Small.columns L.subtype U.left.b = A.reduced ∧
      MvPowerSeries.map L.subtype U.right.f = B.h ∧
      ContactDescent.Small.columns L.subtype U.right.b = B.reduced ∧
      Reduced (MvPowerSeries.map ι U.left.f) (MvPowerSeries.map ι U.right.f) true
        (ContactDescent.Small.columns ι U.left.b) (ContactDescent.Small.columns ι U.right.b) ∧
      ¬ Through 22 (MvPowerSeries.map ι U.left.f) (MvPowerSeries.map ι U.right.f) ∧
      (∀ (X : Spec F A.residual A₁) (Y : Spec F B.residual A₂),
        X.h = MvPowerSeries.map ι U.left.f → Y.h = MvPowerSeries.map ι U.right.f →
        X.Square → Y.Square → X.Classify → Y.Classify →
        X.AtKoszul (ContactDescent.Small.columns ι U.left.b) →
        Y.AtKoszul (ContactDescent.Small.columns ι U.right.b) →
        Nonempty (X.Keller Y true)) := by
  obtain ⟨L,hL,ι,U,v,hp,ha,hq,hb,p,bad⟩ :=
    across_packet M ext roots ex.existence step.transport r ne
  refine ⟨L,hL,ι,U,v,hp,ha,hq,hb,p,bad,?_⟩
  intro X Y x y s t u u' z z'
  rw [← x,← y] at p
  exact X.keller_smith_reduced Y p cmp s t u u' z.map z'.map

end First
end HigherReconstruction.D5Contact.Formal.Geometry
