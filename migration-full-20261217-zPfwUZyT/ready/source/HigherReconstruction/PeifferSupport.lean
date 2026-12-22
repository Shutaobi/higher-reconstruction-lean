import HigherReconstruction.PeifferFiniteLength

/-! # J = √(m Z(A)) = √(t Z(A))

The centre is finite over each coefficient ring by injection into A.
Modulo the parameter its dimension over k is finite. Its Jacobson radical
therefore acts nilpotently by the finite-length argument. The reverse
inclusion follows by Nakayama in each residue field of the centre.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries IsLocalRing
universe u
variable {k A T : Type u} [Field k] [Ring A] [Algebra k A]
  [CommRing T] [Algebra k T] [Algebra T A] [IsScalarTower k T A]
  [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T] {t : T} (ht : t ∈ maximalIdeal T)


section Reduction
variable {R : Type u} [CommRing R]

theorem radical_of_finite (k : Type u) [Field k] [Algebra k R]
    (P : Ideal R) [Module.Finite k (R ⧸ P)] (hp : P ≤ Ideal.jacobson ⊥) :
    Ideal.jacobson (⊥ : Ideal R) = P.radical := by
  refine le_antisymm ?_ ((Ideal.isRadical_jacobson _).radical_le_iff.mpr hp)
  obtain ⟨n,hn⟩ := finite_nil k (V:=R ⧸ P) (Ideal.jacobson (⊥ : Ideal R)) le_rfl
  intro x hx
  refine ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  have h := hn 1 (x^n) (Ideal.pow_mem_pow hx n)
  rw [Algebra.smul_def,mul_one] at h
  exact h

omit [Algebra k T] [IsAdicComplete (maximalIdeal T) T] in
theorem central_ideal [Algebra T R] [Module.Finite T R] :
    Ideal.map (algebraMap T R) (maximalIdeal T) ≤ Ideal.jacobson ⊥ := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro z hz
  change algebraMap T R z ∈ Ideal.jacobson (⊥ : Ideal R)
  apply Ideal.mem_sInf.mpr
  rintro M ⟨_,hM⟩
  simpa only [Algebra.smul_def,mul_one] using
    (PeifferBar.SemiLocal.residue_kills T R ⟨M,hM⟩ hz 1)

theorem finite_quotient_X (k : Type u) [Field k] [Algebra k R] [Algebra (O k) R]
    [IsScalarTower k (O k) R] [Module.Finite (O k) R] :
    Module.Finite k (R ⧸ Ideal.span {algebraMap (O k) R X}) := by
  let I := Ideal.span {algebraMap (O k) R X}
  haveI : Module.Finite (O k) (R ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (O k) I).toLinearMap
      (Ideal.Quotient.mkₐ_surjective (O k) I)
  apply bounded_finite (k:=k) (M:=R ⧸ I) 1
  intro x
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [pow_one]
  change (X : O k) • Ideal.Quotient.mkₐ (O k) I r = 0
  rw [← map_smul,Algebra.smul_def]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (I.mul_mem_right r (Ideal.subset_span (Set.mem_singleton _)))

end Reduction

variable [IsNoetherianRing T] [Module.Finite T A]
  [Module.Finite k (A ⧸ fibre k A t)]

include ht in
theorem centre_finite :
    Module.Finite k ((Subalgebra.center T A) ⧸
      Ideal.span {algebraMap T (Subalgebra.center T A) t}) := by
  letI := parameterAlgebra k A ht
  letI := compatible (k:=k) (A:=A) ht
  letI : Module.Finite k (A ⧸ atX k A) := by rw [fibre_eq ht]; infer_instance
  letI := CompletedBarFiniteAdic.finite_complete_maximal (R:=T) A
  letI := finite (separated_of_base (maximalIdeal T) t ht (scalar_X (k:=k) (A:=A) ht))
  let Z := Subalgebra.center T A
  letI := parameterAlgebra k Z ht
  letI := compatible (k:=k) (A:=Z) ht
  let f : Z →ₗ[O k] A := {
    toFun := Subtype.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  letI := Series.isNoetherian k
  letI := Module.Finite.of_injective f Subtype.val_injective
  have h : algebraMap (O k) Z X = algebraMap T Z t := by
    change algebraMap T Z (evaluate ht (X:O k)) = _
    rw [evaluate_X]
  change Module.Finite k (Z ⧸ Ideal.span {algebraMap T Z t})
  rw [← h]
  exact finite_quotient_X k

include k ht in
theorem centre_radicals :
    let Z := Subalgebra.center T A
    let J := Ideal.jacobson (⊥ : Ideal Z)
    J = (Ideal.map (algebraMap T Z) (maximalIdeal T)).radical ∧
    J = (Ideal.span {algebraMap T Z t}).radical := by
  let Z := Subalgebra.center T A
  let P := Ideal.span {algebraMap T Z t}
  let M := Ideal.map (algebraMap T Z) (maximalIdeal T)
  haveI : Module.Finite T Z := Module.Finite.of_injective Z.val.toLinearMap Subtype.val_injective
  have hM : M ≤ Ideal.jacobson ⊥ := central_ideal
  have hP : P ≤ M := by
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    exact Ideal.mem_map_of_mem _ ht
  haveI : Module.Finite k (Z ⧸ P) := centre_finite (k:=k) (A:=A) ht
  have e := radical_of_finite k P (hP.trans hM)
  exact ⟨le_antisymm (e.le.trans (Ideal.radical_mono hP))
    ((Ideal.isRadical_jacobson _).radical_le_iff.mpr hM),e⟩

#print axioms radical_of_finite
#print axioms centre_radicals
end HigherReconstruction.ResidueDual.Series

