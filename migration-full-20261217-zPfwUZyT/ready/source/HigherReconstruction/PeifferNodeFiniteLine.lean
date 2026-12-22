import HigherReconstruction.PeifferNodeFiniteDivisor
import HigherReconstruction.PeifferLocalSeries
import HigherReconstruction.NBSupport

/-! # The formal-line algebra determines a support locus of dimension at most one

The T-action on the quotient need not be onto the line.  Use finite
descent of scalar divisibility and the actual stable endomorphism
support calculation, not a geometric bound on Sing(T). -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient FiniteQuotient.Standard PowerSeries
open Series
universe u
variable {k T A H : Type u} [Field k] [CommRing T] [IsNoetherianRing T]
  [Ring A] [Algebra T A] [Module.Finite T A] [Algebra k A]

theorem finite_line (θ : A ≃ₐ[k] O k) :
    DimensionAtMostOne {P : Ideal T | supportIdeal T A ≤ P} := by
  intro P Q N _ q z h _ _ pq qn
  change supportIdeal T A ≤ P at h
  have g := h.trans pq.le
  have g' := g.trans qn.le
  obtain ⟨x,hx,hp⟩ : ∃ x ∈ Q, x ∉ P := by
    by_contra! t
    exact pq.not_ge t
  let f := algebraMap T A
  have fx : θ (f x) ≠ 0 := fun e =>
    hp (h (show x ∈ supportIdeal T A from θ.injective (by rw [e,map_zero])))
  apply qn.not_ge
  intro y hy
  have van : coeff 0 (θ (f y)) = 0 := by
    by_contra nz
    obtain ⟨v,hv⟩ := (unit_of_nonzero _ nz).exists_right_inv
    obtain ⟨a,rfl⟩ := θ.surjective v
    apply N.ne_top_iff_one.mp z.ne_top
    apply finite_divisor N z g' hy a
    apply θ.injective
    rw [map_one,map_one,map_mul]
    exact hv.symm
  have div : X ∣ θ (f y) :=
    X_dvd_iff.mpr (by rw [←coeff_zero_eq_constantCoeff_apply]; exact van)
  rcases principal_or_zero (Ideal.span {θ (f x)}) with e|⟨n,e⟩
  · exact (fx (Ideal.span_singleton_eq_bot.mp e)).elim
  · have hd : θ (f y)^n ∈ Ideal.span {θ (f x)} := by
      rw [e]
      exact Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd div n)
    obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hd
    obtain ⟨a,rfl⟩ := θ.surjective v
    apply q.mem_of_pow_mem n
    apply finite_divisor Q q g hx a
    apply θ.injective
    rw [map_pow,map_pow,map_mul]
    exact hv

variable [Algebra k T] [IsDomain T] [AddCommGroup H] [Module k H] [Module T H]
  [IsScalarTower k T H] [Module.Finite T H]

def lineLocus (θ : (C T H).A k ≃ₐ[k] O k) : Locus T H where
  singular := {P : Ideal T | supportIdeal T ((C T H).A k) ≤ P}
  dim := by
    haveI := (C T H).finite k
    exact finite_line θ
  regular := by
    intro P _ out
    by_contra n
    exact out ((Recognition.support_iff k P).mpr n)

#print axioms finite_line
#print axioms lineLocus
end HigherReconstruction.ResidueDual.Node

