import HigherReconstruction.PeifferCentreSlots
import HigherReconstruction.PeifferOrdinaryOrbit
import HigherReconstruction.ILParameter

/-!
The target denominator in the fixed-map comparison is the image of the
source geometric parameter, not an independently selected element.
Transport its principal radical through the actual centre equivalence.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series

open PowerSeries IsLocalRing
universe v
variable {k T U A B : Type v} [Field k]
  [CommRing T] [CommRing U] [Ring A] [Ring B]
  [Algebra k T] [Algebra k U] [Algebra k A] [Algebra k B]
  [Algebra T A] [Algebra U B]

def transportedDenominator (φ : A ≃ₐ[k] B) (t : T) : Subalgebra.center U B :=
  (Subring.centerCongr φ.toRingEquiv) (algebraMap T (Subalgebra.center T A) t)

omit [Algebra k T] [Algebra k U] in
theorem transportedDenominator_val (φ : A ≃ₐ[k] B) (t : T) :
    (transportedDenominator (U:=U) φ t).val = φ (algebraMap T A t) := rfl

omit [Algebra k U] in
theorem transportedDenominator_construct
    [IsScalarTower k T A] [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T]
    [IsNoetherianRing T] [Module.Finite T A]
    {t : T} (ht : t ∈ maximalIdeal T) [Module.Finite k (A ⧸ fibre k A t)]
    (φ : A ≃ₐ[k] B) :
    (transportedDenominator (U:=U) φ t).val =
      φ ((construct (k:=k) (A:=A) ht).chart.g (X : O k)) := by
  rw [transportedDenominator_val,construct_X]

theorem transportedDenominator_radical
    [IsScalarTower k T A] [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T]
    [IsNoetherianRing T] [Module.Finite T A]
    [IsScalarTower k U B] [IsLocalRing U] [IsAdicComplete (maximalIdeal U) U]
    [IsNoetherianRing U] [Module.Finite U B]
    {t : T} {b : U} (ht : t ∈ maximalIdeal T) (hb : b ∈ maximalIdeal U)
    [Module.Finite k (A ⧸ fibre k A t)] [Module.Finite k (B ⧸ fibre k B b)]
    (φ : A ≃ₐ[k] B) :
    letI := parameterAlgebra k (Subalgebra.center U B) hb
    (Ideal.span {algebraMap (O k) (Subalgebra.center U B) (X : O k)}).radical =
      (Ideal.span {transportedDenominator (U:=U) φ t}).radical := by
  let ZA := Subalgebra.center T A
  let ZB := Subalgebra.center U B
  letI := parameterAlgebra k ZB hb
  let e : ZA ≃+* ZB := Subring.centerCongr φ.toRingEquiv
  let a : ZA := algebraMap T ZA t
  let J : Ideal ZA := Ideal.span {a}
  have hker : RingHom.ker e.toRingHom ≤ J :=
    (RingHom.ker_coe_equiv e).le.trans bot_le
  have htransport := congrArg (Ideal.map e.toRingHom)
    (centre_radicals (k:=k) (A:=A) ht).2
  change Ideal.map e.toRingHom (Ideal.jacobson (⊥ : Ideal ZA)) =
    Ideal.map e.toRingHom J.radical at htransport
  rw [Ideal.map_jacobson_of_bijective (f:=e.toRingHom) e.bijective,Ideal.map_bot,
    Ideal.map_radical_of_surjective e.surjective hker] at htransport
  have hJ : Ideal.map e.toRingHom J =
      Ideal.span {transportedDenominator (U:=U) φ t} := by
    change Ideal.map e.toRingHom (Ideal.span {a}) = Ideal.span {e a}
    rw [Ideal.map_span,Set.image_singleton]
    rfl
  have hX : algebraMap (O k) ZB (X : O k) = algebraMap U ZB b := by
    change algebraMap U ZB (evaluate hb (X : O k)) = algebraMap U ZB b
    rw [evaluate_X]
  change (Ideal.span {algebraMap (O k) ZB (X : O k)}).radical = _
  rw [hX]
  exact (centre_radicals (k:=k) (A:=B) hb).2.symm.trans
    (htransport.trans (congrArg Ideal.radical hJ))

#print axioms transportedDenominator_construct
#print axioms transportedDenominator_radical
end HigherReconstruction.ResidueDual.Series

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
open ResidueDual ResidueDual.Series FiniteQuotient FiniteQuotient.Standard
open PowerSeries IsLocalRing
universe v
set_option maxHeartbeats 1400000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] Standard.stable_finite Corner.finite

variable {k T U M N : Type v} [Field k] [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [IsLocalRing T] [IsLocalRing U]
  [IsNoetherianRing T] [IsNoetherianRing U] [IsDomain T] [IsDomain U]
  [AddCommGroup M] [AddCommGroup N] [Module T M] [Module U N]
  [Module k M] [Module k N] [IsScalarTower k T M] [IsScalarTower k U N]
  [Module.Finite T M] [Module.Finite U N]

omit [IsLocalRing T] [IsNoetherianRing T] [IsDomain T] [Module.Finite T M] in
private theorem ordinaryFibre (t : T) [Module.Finite k (Stable T M ⧸ fibre k (Stable T M) t)] :
    Module.Finite k ((C T M).A k ⧸ fibre k ((C T M).A k) t) := by
  let e := (Standard.actual (T:=T) (M:=M) k).toLinearEquiv
  have hm : (fibre k (Stable T M) t).map e.toLinearMap = fibre k ((C T M).A k) t := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨e y,(Standard.actual_smul k t y).symm⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨y,rfl⟩ := e.surjective z
      exact ⟨t • y,⟨y,rfl⟩,Standard.actual_smul k t y⟩
  let q := Submodule.Quotient.equiv
    (fibre k (Stable T M) t) (fibre k ((C T M).A k) t) e hm
  exact Module.Finite.of_surjective q.toLinearMap q.surjective

private def manuscriptParameter (A : Order k T M) : ParameterChoice k T (Stable T M) :=
  chooseParameter A.res (Standard.stableDim k A.locus.generator)

variable [IsAdicComplete (maximalIdeal T) T] [IsAdicComplete (maximalIdeal U) U]

theorem ordinary_transported_denominator_radical (A : Order k T M) (B : Order k U N)
    (φ : (C T M).A k ≃ₐ[k] (C U N).A k) :
    let t := manuscriptParameter A
    let b := manuscriptParameter B
    letI := parameterAlgebra k (Subalgebra.center U ((C U N).A k)) b.ht
    (Ideal.span {algebraMap (O k) (Subalgebra.center U ((C U N).A k)) (X : O k)}).radical =
      (Ideal.span {transportedDenominator (U:=U) φ t.t}).radical := by
  let t := manuscriptParameter A
  let b := manuscriptParameter B
  letI := t.closed
  letI := b.closed
  letI := ordinaryFibre (k:=k) (T:=T) (M:=M) t.t
  letI := ordinaryFibre (k:=k) (T:=U) (M:=N) b.t
  exact transportedDenominator_radical t.ht b.ht φ

#print axioms ordinary_transported_denominator_radical
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
