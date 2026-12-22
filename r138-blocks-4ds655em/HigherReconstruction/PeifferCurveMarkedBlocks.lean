import HigherReconstruction.PeifferCurveOriginReadback
import HigherReconstruction.NRBridge
import HigherReconstruction.JCLift

/-! §7.4, TeX 3147–3151. Test the *specified* stable map on the actual
two original block endomorphism rings. The second endpoint may be
represented by any block matrix; no lift of φ to an algebra map of
endomorphism rings is assumed. In the nonisolated branch the map
returned by the ordinary argument need not be φ. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000
variable {k R U M N : Type} [Field k] [CommRing R] [CommRing U]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module U N]
  [Algebra k R] [Algebra k U] [Module k M] [Module k N]
  [IsScalarTower k R M] [IsScalarTower k U N]

variable (z : DG.Zigzag (Source.dg ((C R M).data k)) (Source.dg ((C U N).data k)))
  (φ : Stable R M ≃ₐ[k] Stable U N)

/-- All four blocks are allowed on both sides. Only the lower-right
blocks survive and are compared modulo maps through finite free modules. -/
theorem induced_blocks (x : Module.End R (R × M)) (y : Module.End U (U × N)) :
    induced ((C R M).data k) ((C U N).data k) z ((C R M).read k x) = (C U N).read k y ↔
      stableInduced z (Ideal.Quotient.mk (freeIdeal R M) (clip x)) =
        Ideal.Quotient.mk (freeIdeal U N) (clip y) := by
  have e : (actual (T:=U) (M:=N) k).symm (induced ((C R M).data k) ((C U N).data k) z ((C R M).read k x)) =
      (actual (T:=U) (M:=N) k).symm ((C U N).read k y) ↔
      induced ((C R M).data k) ((C U N).data k) z ((C R M).read k x) = (C U N).read k y :=
    (actual (T:=U) (M:=N) k).symm.injective.eq_iff
  rw [← e, actual_inv k y, ← actual_inv k x]
  simp only [stableInduced, stableMark, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]

def ReadsBlocks : Prop :=
  ∀ (x : Module.End R (R × M)) (y : Module.End U (U × N)),
    induced ((C R M).data k) ((C U N).data k) z ((C R M).read k x) = (C U N).read k y ↔
      φ (Ideal.Quotient.mk (freeIdeal R M) (clip x)) =
        Ideal.Quotient.mk (freeIdeal U N) (clip y)

theorem readsBlocks_iff : ReadsBlocks z φ ↔ stableInduced z = φ := by
  constructor
  · intro h
    apply AlgEquiv.ext
    intro a
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g,hg⟩ := Ideal.Quotient.mk_surjective
      (φ (Ideal.Quotient.mk (freeIdeal R M) f))
    have e := (induced_blocks z (push f) (push g)).mp ((h (push f) (push g)).mpr hg.symm)
    rw [clip_push,clip_push] at e
    exact e.trans hg
  · intro h x y
    rw [induced_blocks z x y,h]

theorem blocks_full_iff :
    (∃ w : DG.Zigzag (Source.dg ((C R M).data k)) (Source.dg ((C U N).data k)), ReadsBlocks w φ) ↔
      fullOver ((C R M).data k) ((C U N).data k) (stated φ) := by
  refine Iff.trans ?_ (ordinary_iff ((C R M).data k) ((C U N).data k) (stated φ))
  exact exists_congr fun w => (readsBlocks_iff w φ).trans (stableInduced_mark_iff w φ)

variable [IsLocalRing R] (ψ : (C R M).A k ≃ₐ[k] (C U N).A k)

/-- The original existential lift gives a *single* zigzag reading all
blocks; its stable mark is forced to be φ in the isolated case only. -/
theorem origin_blocks (o : Origin φ ψ) (l : fullOver ((C R M).data k) ((C U N).data k) ψ) :
    ∃ w : DG.Zigzag (Source.dg ((C R M).data k)) (Source.dg ((C U N).data k)),
      induced ((C R M).data k) ((C U N).data k) w = ψ ∧ ReadsBlocks w (stableMark ψ) ∧
        (Isolated R → ReadsBlocks w φ) := by
  have has : ∃ w : DG.Zigzag (Source.dg ((C R M).data k)) (Source.dg ((C U N).data k)), induced ((C R M).data k) ((C U N).data k) w = ψ := by
    by_cases hi : Isolated R
    · exact (ordinary_iff ((C R M).data k) ((C U N).data k) ψ).mpr l
    · exact o.2 hi
  obtain ⟨w,hw⟩ := has
  have ew : stableInduced w = stableMark ψ := congrArg stableMark hw
  exact ⟨w,hw,(readsBlocks_iff w _).mpr ew,
    fun hi => (readsBlocks_iff w φ).mpr (ew.trans ((origin_readback φ ψ o).1 hi))⟩

#print axioms induced_blocks
#print axioms readsBlocks_iff
#print axioms blocks_full_iff
#print axioms origin_blocks
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]

open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)

open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M]
  (G : A.Model)

set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

namespace Unmarked
variable {A G} (i : A.Unmarked G)
variable {U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U]
  [IsNoetherianRing U] [IsDomain U] [AddCommGroup N] [Module U N]
  [Module.Finite U N] [Module k N] [IsScalarTower k U N]
  [IsAdicComplete (maximalIdeal U) U] {B : Order k U N}
  [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S U]
  [IsScalarTower B.S U N] [IsScalarTower k B.S N] {J : B.Model}
  (j : B.Unmarked J)
  (iw : NCCR.IW.Criterion k)
  (cos : letI := A.active; COS.HasEnvelope i.transfer.M i.transfer.m)

variable (φ : Stable R M ≃ₐ[k] Stable U N)
  (nul : AffineNullstellensatz k)

include iw cos nul in
theorem marked_blocks :
    (∃ w : PCDual.Ordinary.DG.Zigzag (Source.dg ((C R M).data k)) (Source.dg ((C U N).data k)),
      OneCurve.ReadsBlocks w φ) ↔ i.corresponds j (OneCurve.stated φ) :=
  (OneCurve.blocks_full_iff φ).trans (i.marked j iw cos φ nul)

#print axioms marked_blocks
end Unmarked
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
