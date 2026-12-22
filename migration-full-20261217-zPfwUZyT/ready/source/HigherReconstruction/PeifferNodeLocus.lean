import HigherReconstruction.PeifferNodeAxis
import HigherReconstruction.PeifferLocalSeries

/-! # The actual locus input to the reconstruction criterion for a node
Any nonzero parameter ideal on k[[s]] contains a power of every
nonunit, so two strict specialization steps over the line are impossible.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
open FiniteQuotient PowerSeries
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

theorem one_dimensional (f : S →ₐ[k] O k) (onto : Function.Surjective f)
    {P Q N : Ideal S} (q : Q.IsPrime) (z : N.IsPrime) (h : RingHom.ker f ≤ P)
    (pq : P < Q) (qn : Q < N) : False := by
  obtain ⟨x,hx,hp⟩ : ∃ x ∈ Q, x ∉ P := by
    by_contra! g
    exact pq.not_ge g
  have fx : f x ≠ 0 := fun e => hp (h (show x ∈ RingHom.ker f from e))
  have g : RingHom.ker f ≤ Q := h.trans pq.le
  have g' := g.trans qn.le
  apply qn.not_ge
  intro y hy
  have van : coeff 0 (f y) = 0 := by
    by_contra nz
    obtain ⟨w,hw⟩ := (Series.unit_of_nonzero (f y) nz).exists_right_inv
    obtain ⟨t,rfl⟩ := onto w
    have h1 : 1-y*t ∈ N := g' (show 1-y*t ∈ RingHom.ker f from by
      change f (1-y*t)=0
      rw [map_sub,map_one,map_mul,hw,sub_self])
    exact N.ne_top_iff_one.mp z.ne_top (by
      simpa only [sub_add_cancel] using N.add_mem h1 (N.mul_mem_right t hy))
  have div : X ∣ f y := X_dvd_iff.mpr (by rw [←coeff_zero_eq_constantCoeff_apply];exact van)
  rcases Series.principal_or_zero (Ideal.span {f x}) with e|⟨n,e⟩
  · exact (fx (Ideal.span_singleton_eq_bot.mp e)).elim
  · have hd : f y ^ n ∈ Ideal.span {f x} := by
      rw [e]
      exact Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd div n)
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hd
    obtain ⟨t,rfl⟩ := onto u
    have hz : y^n-x*t ∈ Q := g (show y^n-x*t ∈ RingHom.ker f from by
      change f (y^n-x*t)=0
      rw [map_sub,map_pow,map_mul,hu,sub_self])
    apply q.mem_of_pow_mem n
    simpa only [sub_add_cancel] using Q.add_mem hz (Q.mul_mem_right t hx)

namespace Reflection
variable (r : Reflection k S) [NeZero (2:k)]

theorem line_dimension : DimensionAtMostOne r.singular := by
  intro P Q N p q z hp _ _ pq qn
  exact one_dimensional r.axis r.axis_onto q z ((r.in_locus P p).mp hp) pq qn

def locus : Locus r.base r.anti :=
  ⟨r.singular,r.line_dimension,r.locally⟩

end Reflection

def nodeLocus (k : Type u) [Field k] [NeZero (2:k)] :=
  (reflection k).locus

#print axioms one_dimensional
#print axioms nodeLocus
end HigherReconstruction.ResidueDual.Node

