import HigherReconstruction.D5GeoTimeSolution

/-!
# The moment lifting lemma on completed D₅ path algebras

Joint degree gives arrows and t degree one (half the auxiliary weight).
The scalar substitution is uniquely determined; filtration comparison
is pointwise on both directions. The construction actually only needs
the tangent time condition for this joint degree.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

namespace Ordered


variable {a b : Weyl.Vec (Base K)} {T : Z b}

def scalars (b : Weyl.Vec (Base K)) : Algebra K (Space b) :=
  ((algebraMap (Base K) (Space b)).comp PowerSeries.C).toAlgebra'
    (fun k z => Algebra.commutes (PowerSeries.C k) z)

attribute [local instance] scalars

def Change.Compatible.linear {C : Change K} (g : C.Compatible a b) :
    Space a ≃ₐ[K] Space b := by
  refine AlgEquiv.ofRingEquiv (f:=g.iso) ?_
  intro k
  have e := g.iso_scalar k 1
  rw [map_one,Algebra.smul_def,Algebra.smul_def,mul_one,mul_one] at e
  exact e

structure Identification (a b : Weyl.Vec (Base K)) where
  iso : Space a ≃ₐ[K] Space b
  marked : ∀ i : V, iso (vertex a i) = vertex b i
  jets : ∀ p n, iso p ∈ depth b n ↔ p ∈ depth a n

namespace Identification
variable (g : Identification a b)

theorem inverse_jets (q : Space b) (n : ℕ) : g.iso.symm q ∈ depth a n ↔ q ∈ depth b n := by
  rw [← g.jets,g.iso.apply_symm_apply]

def symm : Identification b a where
  iso := g.iso.symm
  marked i := by rw [← g.marked,g.iso.symm_apply_apply]
  jets := g.inverse_jets

def trans {d : Weyl.Vec (Base K)} (h : Identification b d) : Identification a d where
  iso := g.iso.trans h.iso
  marked i := by rw [AlgEquiv.trans_apply,g.marked,h.marked]
  jets p n := (h.jets _ _).trans (g.jets _ _)

end Identification

theorem leading_low {β : Weyl.Vec K} (ha : HasLeading a β) (i : V) :
    a i ∈ ideal K ^ 2 := by
  have h := Ideal.pow_le_pow_right (by decide : 2≤3) (ha i)
  have u : PowerSeries.C (β i) * (t:Base K)^2 ∈ ideal K ^ 2 := by
    apply Ideal.mul_mem_left
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) 2
  simpa only [sub_add_cancel] using (ideal K ^ 2).add_mem h u

def atT (T : Z b) (h : TangentTime T) : Base K →+* Z b :=
  (substitution_exists h).exists.choose

theorem atT_spec (h : TangentTime T) : AtTime T (atT T h) :=
  (substitution_exists h).exists.choose_spec

theorem moment_lift {β : Weyl.Vec K} (ha : HasLeading a β) (hb : HasLeading b β)
    (nd : Weyl.momentE β ≠ 0) (ht : TangentTime T)
    (trace : tr (ideal K) b ((stdD b).Evalue (atT T ht ∘ a)) = 0) :
    ∃ g : Identification a b, g.iso (algebraMap (Base K) (Space a) t) = (T:Space b) ∧
      Tangent b (fun j => g.iso (standard a j)) := by
  obtain ⟨C,g,e,h⟩ := compatible_change ht (atT_spec ht) (leading_low ha) (leading_low hb)
    ha hb nd trace
  refine ⟨⟨g.linear,g.iso_vertex,g.iso_jets⟩,g.iso_time.trans e,?_⟩
  change Tangent b (fun j => g.iso (standard a j))
  simp only [g.iso_arrow]
  exact h


end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
