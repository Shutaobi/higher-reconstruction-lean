import HigherReconstruction.PeifferContactPotential
import HigherReconstruction.PeifferNodeFlagQuotient

/-! # More pairs give a proper quotient

No numerical formula for the dimension of a power-series quotient is
assumed. The deleted axis survives because the source has order ≥ 2;
the residual equations need only be contact equivalent. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries Axis.Residual Axis.Residual.Small
open scoped Classical
namespace Split
universe u
variable {k I J U V : Type u} [Field k] [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype U] [DecidableEq U] [Fintype V]
  (A : Split k I J) (B : Split k U V)
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200

open PrimeGrowth
variable [CharZero k]
theorem proper_quotient (roots : HHPrimitive.Block.RootCondition k)
    (o : A.o.isSome = B.o.isSome) (h : Contact A.h B.h) (m : Fintype.card V < Fintype.card J) :
    Drops (Hyp A.potential) (Hyp B.potential) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le m.le
  have ns : ¬ Function.Surjective f := fun s => m.not_ge (Fintype.card_le_of_surjective f s)
  obtain ⟨j,hj⟩ : ∃ j, ¬∃ i, f i = j := not_forall.mp ns
  obtain ⟨F,u,s,_,e,d⟩ := A.onto_equation B roots o h f
  let I₁ := Ideal.span {A.potential}
  let I₂ := Ideal.span {B.potential}
  let π := (Ideal.Quotient.mk I₂).comp F.toRingHom
  have ker : ∀ x ∈ I₁, π x = 0 := by
    change I₁ ≤ RingHom.ker π
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change F A.potential ∈ I₂
    rw [e]
    exact I₂.mul_mem_left u (Ideal.subset_span (Set.mem_singleton _))
  have a : A.potential ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^2 :=
    Polar.order A.order
  refine ⟨Ideal.Quotient.lift I₁ π ker,?_,_,
    ResidueDual.Node.Chart.axis_survives a (A.y j),?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z,rfl⟩ := s y
    exact ⟨Ideal.Quotient.mk I₁ z,rfl⟩
  · change Ideal.Quotient.mk I₂ (F (X (A.y j))) = 0
    rw [d j hj,map_zero]

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [IsDomain R] [IsDomain S]
  (a : R ≃ₐ[k] Hyp A.potential) (b : S ≃ₐ[k] Hyp B.potential)
  (dr : Three R) (ds : Three S)

include a b dr ds in
theorem pair_count (roots : HHPrimitive.Block.RootCondition k)
    (o : A.o.isSome = B.o.isSome) (h : Contact A.h B.h) :
    Fintype.card J = Fintype.card V := by
  rcases lt_trichotomy (Fintype.card J) (Fintype.card V) with l|l|l
  · have p := (B.proper_quotient A roots o.symm h.symm l).transport b.toRingEquiv
      a.symm.toRingEquiv
    exact (p.impossible ds.2 dr.1).elim
  · exact l
  · have p := (A.proper_quotient B roots o h l).transport a.toRingEquiv b.symm.toRingEquiv
    exact (p.impossible dr.2 ds.1).elim

#print axioms proper_quotient
#print axioms pair_count
end Split
end HigherReconstruction.Characteristic.K.HExt.Polar

