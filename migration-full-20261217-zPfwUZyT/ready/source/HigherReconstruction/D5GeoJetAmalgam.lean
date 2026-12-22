import HigherReconstruction.D5GeoJetNormalized
import HigherReconstruction.D5GeoJetArithmetic
import HigherReconstruction.D5GeoJetField

/-! Detect the two parameters over a common overfield. Neither a
resolution nor the chosen splitting is descended. The split axes are
retained literally, and the square root is taken before extension. -/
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

def recolor (c : k) (p : MvPowerSeries (residual c M).residual F)
    (hp : p ∈ IsLocalRing.maximalIdeal _ ^ 3) :
    Split F Formal.V ((germ c).pairIndex M) where
  y := (residual c M).y
  w := (residual c M).w
  o := (residual c M).o
  coord := (residual c M).coord
  h := p
  order := hp

variable {L : Type} [Field L] [Algebra L k] [Algebra L F] (a : Amalgam L k F)

/-- The specified residual series may have different names over the
two fields. Their ambient split potentials, and the original equation,
are compared over one overfield with the specified embeddings. -/
theorem same_split (p : MvPowerSeries (residual c M).residual L)
    (h : MvPowerSeries.map (algebraMap L k) p = (residual c M).h)
    (hp : MvPowerSeries.map (algebraMap L F) p ∈ IsLocalRing.maximalIdeal _ ^ 3) :
    Contact (H_c (a.left c))
      (MvPowerSeries.map a.right (recolor M c (MvPowerSeries.map (algebraMap L F) p) hp).potential) := by
  letI : Algebra k a.L := a.left.toAlgebra
  have q := ContactDescent.Disk.ascend a.L
    (((germ c).split_contact M).trans ((germ c).split M).contact)
  let A := residual c M
  change Contact (MvPowerSeries.map a.left (H_c c))
    (MvPowerSeries.map a.left (splitF A.y A.w A.o (residual c M).h)) at q
  change Contact (H_c (a.left c))
    (MvPowerSeries.map a.right (splitF A.y A.w A.o (MvPowerSeries.map (algebraMap L F) p)))
  rw [scale_H,scale_split,← h,a.series L k F] at q
  rw [scale_split]
  exact q

variable [CharZero F]
theorem overfield_eq (roots : HHPrimitive.Block.RootCondition F)
    (p : MvPowerSeries (residual c M).residual L)
    (q : MvPowerSeries (residual d M).residual L)
    (h : MvPowerSeries.map (algebraMap L k) p = (residual c M).h)
    (s : MvPowerSeries.map (algebraMap L k) q = (residual d M).h)
    (hp : MvPowerSeries.map (algebraMap L F) p ∈ IsLocalRing.maximalIdeal _ ^ 3)
    (hq : MvPowerSeries.map (algebraMap L F) q ∈ IsLocalRing.maximalIdeal _ ^ 3)
    (eq : Through 22 (MvPowerSeries.map (algebraMap L F) p)
      (MvPowerSeries.map (algebraMap L F) q)) :
    a.left c = a.left d := by
  letI : CharZero a.L := ⟨fun m n e => Nat.cast_injective (R:=k)
    (a.injective_left (by rw [map_natCast,map_natCast];exact e))⟩
  let A := recolor M c (MvPowerSeries.map (algebraMap L F) p) hp
  let B := recolor M d (MvPowerSeries.map (algebraMap L F) q) hq
  have parity : A.o.isSome = B.o.isSome :=
    (odd_rank c M).2.1.trans (odd_rank d M).2.1.symm
  have count : Fintype.card ((germ c).pairIndex M) = Fintype.card ((germ d).pairIndex M) :=
    (Fintype.card_eq_zero_iff.mpr (odd_rank c M).1).trans
      (Fintype.card_eq_zero_iff.mpr (odd_rank d M).1).symm
  have central := (A.extend_through B roots parity eq count).scale a.right
  have l := Through.of_contact 22 (same_split M a p h hp)
  have r := Through.of_contact 22 (same_split M a q s hq).symm
  exact (Jets22.detect (a.left c) (a.left d)).formal
    (equation_through (l.trans (central.trans r)))

theorem across (roots : HHPrimitive.Block.RootCondition F)
    (p : MvPowerSeries (residual c M).residual L)
    (q : MvPowerSeries (residual d M).residual L)
    (h : MvPowerSeries.map (algebraMap L k) p = (residual c M).h)
    (s : MvPowerSeries.map (algebraMap L k) q = (residual d M).h)
    (hp : MvPowerSeries.map (algebraMap L F) p ∈ IsLocalRing.maximalIdeal _ ^ 3)
    (hq : MvPowerSeries.map (algebraMap L F) q ∈ IsLocalRing.maximalIdeal _ ^ 3)
    (eq : Through 22 (MvPowerSeries.map (algebraMap L F) p)
      (MvPowerSeries.map (algebraMap L F) q)) : c = d := by
  obtain ⟨a⟩ := amalgamation L k F
  exact a.injective_left (overfield_eq M a roots p q h s hp hq eq)

end First
end HigherReconstruction.D5Contact.Formal.Geometry
