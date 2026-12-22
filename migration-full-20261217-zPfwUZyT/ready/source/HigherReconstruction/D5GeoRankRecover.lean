import HigherReconstruction.D5GeoRankActual

/-! Geometric odd branch of the actual D₅ family. The distinction
among normalized residuals no longer needs a recovered point:
rank one by itself supplies both missing pair counts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace First
open ResidueDual.Node.Chart Moment.Transfer Characteristic.K.HExt.Polar
attribute [local instance] local_ring noeth four
variable {K : Type} [Field K] [CharZero K] {c d : K} (M : Morse K)
set_option maxHeartbeats 2200000
set_option maxRecDepth 9600
set_option synthInstance.maxHeartbeats 230000


/-- No dimension, singularity-category or ReadPoint hypothesis. -/
theorem residual_parameters (roots : HHPrimitive.Block.RootCondition K) :
    (germ c).ResidualContact (germ d) M ↔ c = d := by
  constructor
  · intro contact
    let A := (germ c).split M
    let B := (germ d).split M
    have parity : A.o.isSome = B.o.isSome :=
      (odd_rank c M).2.1.trans (odd_rank d M).2.1.symm
    have count : Fintype.card ((germ c).pairIndex M) = Fintype.card ((germ d).pairIndex M) :=
      (Fintype.card_eq_zero_iff.mpr (odd_rank c M).1).trans
        (Fintype.card_eq_zero_iff.mpr (odd_rank d M).1).symm
    have h : Contact A.h B.h := A.residual_contact.trans
      (Contact.trans contact B.residual_contact.symm)
    have x : Contact (germ c).F (germ d).F :=
      ((germ c).split_contact M).trans
        ((A.extend_contact B roots parity h count).trans ((germ d).split_contact M).symm)
    obtain ⟨e⟩ := x.quotient
    exact (Jets22.detect c d).completed.mp
      ⟨((germ c).coords.trans e).trans (germ d).coords.symm⟩
  · rintro rfl
    exact Contact.refl _

open Characteristic.K.HExt DiagonalMixed PointRecovery.Morita
abbrev residual (c : K) (M : Morse K) := ((germ c).split M).normalized

/-- The actual odd endomorphism dgas and the chosen two sets of
Koszul coefficients, not bare existence of another comparison. -/
def OddRead (c d : K) (M : Morse K) : Prop :=
  let A := residual c M
  let B := residual d M
  Splits A.h A.reduced ∧ Deep A.reduced ∧ Splits B.h B.reduced ∧ Deep B.reduced ∧
  Zigzag (model A.reduced true) (model B.reduced true)

theorem odd_read_iff : (germ c).ReadPoint (germ d) M ↔ OddRead c d M := by
  let A := residual c M
  let B := residual d M
  have u : A.o.isSome = true := (odd_rank c M).2.1
  have v : B.o.isSome = true := (odd_rank d M).2.1
  have card : Fintype.card A.residual = Fintype.card B.residual :=
    (odd_rank c M).2.2.trans (odd_rank d M).2.2.symm
  change A.Recovered B ↔ OddRead c d M
  constructor
  · rintro ⟨_,_,p,q,r,s,z⟩
    rw [u,v] at z
    exact ⟨p,q,r,s,z⟩
  · rintro ⟨p,q,r,s,z⟩
    refine ⟨card,u.trans v.symm,p,q,r,s,?_⟩
    rw [u,v]
    exact z

end First
end HigherReconstruction.D5Contact.Formal.Geometry
