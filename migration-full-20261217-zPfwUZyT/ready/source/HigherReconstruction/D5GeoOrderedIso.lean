import HigherReconstruction.D5GeoContextAll

/-!
# Two-sided continuous isomorphism of completed moment quotients

The last equivalence below is the pointwise equality of the two
filtration systems. In particular the forward and inverse ring maps
are both continuous in the joint jet topology.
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

namespace Change
variable {C : Change K} {a b : Weyl.Vec (Base K)}

namespace Compatible
variable (g : C.Compatible a b)

theorem injective : Function.Injective (C.descend a b g.center g.kills) := by
  intro x y h
  obtain ⟨p,rfl⟩ := surj (ideal K) a x
  obtain ⟨q,rfl⟩ := surj (ideal K) a y
  rw [← sub_eq_zero,← map_sub,vanish,← g.exact_kernel,← vanish,map_sub,map_sub]
  exact sub_eq_zero.mpr h

def iso : Space a ≃+* Space b :=
  RingEquiv.ofBijective (C.descend a b g.center g.kills)
    ⟨g.injective,C.descend_surj a b g.center g.kills⟩

theorem iso_paths (p : P K) : g.iso (toA a p) = toA b (C.action p) := rfl

theorem iso_vertex (i : V) : g.iso (vertex a i) = vertex b i :=
  C.descend_vtx a b g.center g.kills i

theorem iso_arrow (j : Edge) : g.iso (standard a j) = toA b (C.U j) :=
  C.descend_arr a b g.center g.kills j

theorem iso_time : g.iso (algebraMap (Base K) (Space a) t) = toA b C.T :=
  C.descend_time a b g.center g.kills

theorem iso_scalar (k : K) (p : Space a) :
    g.iso (PowerSeries.C k • p) = PowerSeries.C k • g.iso p :=
  C.descend_scalar a b g.center g.kills k p

theorem iso_jets (p : Space a) (n : ℕ) : g.iso p ∈ depth b n ↔ p ∈ depth a n := by
  refine ⟨fun h => ?_,C.descend_forward a b g.center g.kills⟩
  obtain ⟨z,hz,h'⟩ := C.descend_strict a b g.center g.kills h
  have e : z=p := g.injective h'
  exact e ▸ hz

theorem inverse_jets (q : Space b) (n : ℕ) : g.iso.symm q ∈ depth a n ↔ q ∈ depth b n := by
  rw [← g.iso_jets,g.iso.apply_symm_apply]

end Compatible
end Change

end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
