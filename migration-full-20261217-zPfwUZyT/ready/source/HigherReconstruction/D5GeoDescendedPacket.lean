import HigherReconstruction.PeifferCountTerminal

/-! Retain the actual countable witness rather than just the existence
of two new equations over the comparison field. Both Koszul columns and
the common model descend; we do not descend any chosen dg intermediates. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar PrimeGrowth Periodic ContactDescent.Small
open Moser.AffineZariski
universe u v
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6500

variable {K : Type v} [Field K]

theorem packet_of_failure
    (ext : Universal k K) (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Existence k (E.split M).normalized.residual)
    (along : Along k (E.split M).normalized.residual (F.split M).normalized.residual)
    (read : E.ReadPoint F M) (bad : ¬ E.ResidualContact F M) :
    let A := (E.split M).normalized
    let B := (F.split M).normalized
    A.o.isSome = B.o.isSome ∧
    ∃ L : Subfield k, Countable L ∧ ∃ (ι : L →+* K)
        (D : Packet L A.residual B.residual A.o.isSome (Coord A.residual A.o.isSome)),
      D.Valid ∧
      MvPowerSeries.map L.subtype D.left.f = A.h ∧ columns L.subtype D.left.b = A.reduced ∧
      MvPowerSeries.map L.subtype D.right.f = B.h ∧ columns L.subtype D.right.b = B.reduced ∧
      Reduced (MvPowerSeries.map ι D.left.f) (MvPowerSeries.map ι D.right.f) A.o.isSome
        (columns ι D.left.b) (columns ι D.right.b) ∧
      ¬ Contact (MvPowerSeries.map ι D.left.f) (MvPowerSeries.map ι D.right.f) := by
  obtain ⟨card,parity,sp,db,sq,dc,z⟩ := read
  rw [←parity] at z
  obtain ⟨L,hL,ι,D,v,hf,hb,hg,hc,r,tr⟩ :=
    ContactDescent.Small.reduce ext ch nul ex along card sp db sq dc z
  exact ⟨parity,L,hL,ι,D,v,hf,hb,hg,hc,r,fun h => bad (tr h)⟩

end HigherReconstruction.ResidueDual.Node.Chart.Equation
