import HigherReconstruction.PeifferSupport
import HigherReconstruction.PeifferNodeFiniteDivisor

/-! # Any cofinite central Jacobson element, not just a parameter from the base

For a faithful finite action of the centre, finite-dimensionality of
the algebra fibre makes the radical of the centre nilpotent on that
fibre.  Divisibility then descends at every prime containing g. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
universe u
variable {T A : Type u} [CommRing T] [Ring A] [Algebra T A]

theorem central_jacobson (g : Subalgebra.center T A) (h : g.val ∈ Ring.jacobson A) :
    g ∈ Ideal.jacobson (⊥ : Ideal (Subalgebra.center T A)) := by
  rw [←Ideal.jacobson_bot] at h
  apply Ideal.mem_jacobson_iff.mpr
  intro y
  obtain ⟨z,hz⟩ := Ideal.mem_jacobson_iff.mp h y.val
  rw [Ideal.mem_bot,sub_eq_zero] at hz
  let u : Subalgebra.center T A := y*g+1
  have wz : z*u.val = 1 := by
    change z * (y.val*g.val+1) = 1
    rw [mul_add,mul_one,←mul_assoc]
    exact hz
  have c := Subalgebra.mem_center_iff.mp u.property
  have vz : u.val*z = 1 := (c z).symm.trans wz
  have cent : z ∈ Subalgebra.center T A := by
    apply Subalgebra.mem_center_iff.mpr
    intro a
    calc
      a*z = z*u.val*(a*z) := by rw [wz,one_mul]
      _ = z*(u.val*a)*z := by simp only [mul_assoc]
      _ = z*a := by rw [←c a,mul_assoc,mul_assoc,vz,mul_one]
  refine ⟨⟨z,cent⟩,?_⟩
  rw [Ideal.mem_bot,sub_eq_zero]
  exact Subtype.ext hz

theorem faithful_principal (k : Type u) [Field k] [Algebra k T] [Algebra k A]
    [IsScalarTower k T A] [IsNoetherian T A]
    (inj : Function.Injective (algebraMap T A)) (g : T)
    (h : g ∈ Ideal.jacobson (⊥ : Ideal T))
    [Module.Finite k (A ⧸ LinearMap.range (LinearMap.lsmul T A g))] :
    Ideal.jacobson (⊥ : Ideal T) = (Ideal.span {g}).radical := by
  let J := Ideal.jacobson (⊥ : Ideal T)
  let V := LinearMap.range (LinearMap.lsmul T A g)
  apply le_antisymm _ ((Ideal.isRadical_jacobson _).radical_le_iff.mpr
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)))
  obtain ⟨n,hn⟩ := finite_nil k (V:=A ⧸ V) J le_rfl
  rw [Ideal.radical_eq_sInf,le_sInf_iff]
  rintro P ⟨hg,hp⟩ x hx
  have hv : x^n • (1:A) ∈ V :=
    (Submodule.Quotient.mk_eq_zero V).mp (hn (V.mkQ 1) _ (Ideal.pow_mem_pow hx n))
  obtain ⟨a,ha⟩ := hv
  apply hp.mem_of_pow_mem n
  have kern : supportIdeal T A ≤ P := by
    intro t ht
    rw [show t=0 from inj ((show algebraMap T A t = 0 from ht).trans (map_zero _).symm)]
    exact P.zero_mem
  apply finite_divisor P hp kern (hg (Ideal.subset_span (Set.mem_singleton _))) a
  change g • a = x^n • (1:A) at ha
  rw [Algebra.smul_def,Algebra.smul_def,mul_one] at ha
  exact ha.symm

#print axioms central_jacobson
#print axioms faithful_principal
end HigherReconstruction.ResidueDual.Series

