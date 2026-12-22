import HigherReconstruction.D5GeoJetAmalgam
import HigherReconstruction.PeifferCountReduction
/-! The one retained countable packet carries both the Koszul coefficients
and the obstruction to an ordinary jet identity. Only its scalar equality
could descend, by field injectivity. -/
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

open ContactDescent.Small
variable [CharZero F]

theorem across_packet
    (ext : Universal k F) (roots : HHPrimitive.Block.RootCondition F)
    (ex : Existence k (residual c M).residual)
    (along : Along k (residual c M).residual (residual d M).residual)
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
      ¬ Through 22 (MvPowerSeries.map ι U.left.f) (MvPowerSeries.map ι U.right.f) := by
  obtain ⟨s,u,s',u',z⟩ := r
  have normalize {I : Type} [Fintype I] [DecidableEq I] (b : I → MvPowerSeries I k) :
      Characteristic.K.HExt.model b true =
        @Characteristic.K.HExt.model k I _ _ (fun i j => Classical.propDecidable (i = j)) b true :=
    congrArg (fun h : DecidableEq I => @Characteristic.K.HExt.model k I _ _ h b true)
      (Subsingleton.elim _ _)
  rw [normalize (residual c M).reduced,normalize (residual d M).reduced] at z
  obtain ⟨L,hL,U,v,hp,ha,hq,hb⟩ := field_model ex along s u s' u' z
  obtain ⟨ι⟩ := ext L hL
  have t := (U.valid_iff ι).mpr v
  refine ⟨L,hL,ι,U,v,hp,ha,hq,hb,
    ⟨(odd_rank c M).2.2.trans (odd_rank d M).2.2.symm,
      t.source.split,t.source.deep,t.target.split,t.target.deep,t.common⟩,?_⟩
  intro eq
  letI : Algebra L k := L.subtype.toAlgebra
  letI : Algebra L F := ι.toAlgebra
  exact ne (across M roots U.left.f U.right.f hp hq
    (t.source.deep.cubic t.source.split) (t.target.deep.cubic t.target.split) eq)

end First
end HigherReconstruction.D5Contact.Formal.Geometry
