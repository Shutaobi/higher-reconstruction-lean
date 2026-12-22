import HigherReconstruction.D5GeoFormalMarking

/-!
# Simultaneous use of ξ(c) in the moment and surface charts

This is the coordinate comparison, not an assertion of existence of a
simultaneous resolution or of its algebraic tilting presentation.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]

open Topology GenericDoubleRoot
open MvPowerSeries (X C)

def axisHom : Base K →+* S K := Section.axis.toRingHom

theorem on_axis (c : K) : axisHom ∘ diskArc c = surfaceArc c := by
  rw [diskArc,map_arc,show axisHom (PowerSeries.X : Base K) = X V.t from Section.axis_X]
  have h : (axisHom (K:=K)).comp PowerSeries.C = C := by
    apply RingHom.ext
    intro a
    exact Section.axis_C a
  rw [h];rfl

theorem on_moment (c : K) : axisHom ∘ momentE (diskArc c) = momentE (surfaceArc c) := by
  rw [map_moment,on_axis]

theorem on_parameters (m : Marking K) (c : K) :
    axisHom ∘ m.over PowerSeries.C (diskArc c) = m.over C (surfaceArc c) := by
  rw [map_marked,on_axis]
  have h : (axisHom (K:=K)).comp PowerSeries.C = C := by
    apply RingHom.ext
    intro a
    exact Section.axis_C a
  rw [h]

namespace Chart
variable {B U : Type*} {Q : QuotientMap K B} {δ : K → U → U} {singular : U → Prop}
  (moment surface : Chart Q δ singular)

variable [CharZero K] [TopologicalSpace K] [TopologicalSpace B] [T2Space B]
  [(𝓝[≠] (0:K)).NeBot]

theorem aligned {hol : (B ≃ B) → Prop}
    (hc : Continuous Q.proj) (klm : Q.KLM hol) (hh : hol (moment.change surface)) :
    ∃ m : Marking K,
      (∀ v, Q.proj (m.over (RingHom.id K) v) = surface.marking (moment.marking.symm (Q.proj v))) ∧
      ∀ c : K,
        axisHom ∘ momentE (diskArc c) = momentE (surfaceArc c) ∧
        axisHom ∘ m.over PowerSeries.C (diskArc c) = m.over C (surfaceArc c) ∧
        m.coordinate (m.raw c) = C (m.s ^ 8) * H_c c ∧
        Nonempty (Marking.hypersurface (m.raw c) ≃ₐ[K] Marking.hypersurface (H_c c)) ∧
        (∀ i j, i ≠ j → diskArc c i ≠ diskArc c j) ∧
        (∀ i j, diskArc c i = -diskArc c j ↔ highest i j) := by
  obtain ⟨m,hm⟩ := moment.compatible surface hc klm hh
  exact ⟨m,hm,fun c => ⟨on_moment c,on_parameters m c,m.transforms c,
    ⟨m.ringEquiv c⟩,distinct c,opposite c⟩⟩

end Chart

end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
