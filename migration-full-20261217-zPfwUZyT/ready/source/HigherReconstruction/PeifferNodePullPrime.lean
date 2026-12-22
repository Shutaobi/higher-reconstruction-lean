import HigherReconstruction.PeifferNodePuncture
import HigherReconstruction.PeifferNodeIsolated

/-! # Strict specialization survives the actual target chart

In particular the nonclosed support prime of the finite quotient is
still nonclosed when pulled all the way back to the ambient disk. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Sing
open D5Contact.Formal.Geometry.Height PowerSeries Residual IsLocalRing
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] {h : O k}
variable (b : S ≃ₐ[k] LocalModel h)

def drop : Ambient k →+* S := b.symm.toRingHom.comp (Ideal.Quotient.mk (ideal h))

theorem drop_surj : Function.Surjective (drop b) :=
  b.symm.surjective.comp Ideal.Quotient.mk_surjective

theorem drop_kernel : RingHom.ker (drop b) = ideal h := by
  ext x
  rw [RingHom.mem_ker]
  change b.symm (Ideal.Quotient.mk (ideal h) x) = 0 ↔ _
  rw [map_eq_zero_iff _ b.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

def pre (p : Ideal S) := Ideal.comap (drop b) p

theorem pre_lt {p q : Ideal S} (lt : p < q) : pre b p < pre b q := by
  refine lt_of_le_not_ge (fun x hx => lt.le (show drop b x ∈ p from hx)) ?_
  intro ge
  apply lt.not_ge
  intro y hy
  obtain ⟨x,rfl⟩ := drop_surj b y
  exact ge (show x ∈ pre b q from hy)

theorem pre_eqn (p : Ideal S) : perturbed h ∈ pre b p :=
  (Ideal.ker_le_comap (drop b) (K:=p)) (by rw [drop_kernel]; exact Ideal.subset_span rfl)

theorem residual_at [NeZero (2:k)] {p q : Ideal S}
    (hp : p.IsPrime) (hq : q.IsPrime) (lt : p < q)
    (c : At (pre b p) (pre b p ^ 2) (perturbed h)) : h = 0 :=
  zero_at_nonclosed (hp.comap _) (hq.comap _) (pre_lt b lt) (pre_eqn b p) c

theorem residual_regular [NeZero (2:k)] {p q : Ideal S}
    (hp : p.IsPrime) (hq : q.IsPrime) (lt : p < q)
    (rule : ParameterRule k) (c : ¬ RegularAt (RingHom.ker (drop b)) (pre b p)) : h = 0 := by
  apply residual_at b hp hq lt
  rw [drop_kernel,ideal,rule (pre b p) (hp.comap _) _ (pre_eqn b p) (perturbed_ne h),not_not] at c
  exact c

#print axioms pre_lt
#print axioms residual_at
#print axioms residual_regular
end HigherReconstruction.ResidueDual.Node.Sing

