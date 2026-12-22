import D5GeoActualCartanSurfaceChart
import D5GeoKLMNearOriginLift
import HigherReconstruction.D5GeoMarking

/-! With the actual surface discriminant chart, the local KLM
input suffices. The analytic moment-side marking remains exactly
a chart for the very same closed-stalk predicate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.QuotientMap
open Filter Topology
universe u v w
variable {K : Type u} [Field K] [CharZero K] [TopologicalSpace K]
variable {B : Type v} [TopologicalSpace B] [T2Space B]
variable {U : Type w} (Q : QuotientMap K B)
variable [ContinuousSMul K (Vec K)] [(𝓝[≠] (0 : K)).NeBot]

theorem actualCartanSurfaceChart_marking_nearOrigin (δ : K → U → U) (surface : U ≃ B)
    (hgrade : ∀ s u, surface (δ s u) = Q.dilation s (surface u))
    (hJac : ∀ b : Vec K, ActualCartanRationalJacobianCriterion b)
    (hres : ∀ (b : Vec K) (p : Ideal (ActualCartanFibreRing b)),
      p.IsMaximal → ActualCartanClosedResidue b p)
    (moment : Chart Q δ (fun u => Q.actualCartanSingularClosedAt (surface u)))
    (hc : Continuous Q.proj) {hol : (B ≃ B) → Prop} (klm : Q.KLMNearOrigin hol)
    (hh : hol (moment.change (Q.actualCartanSurfaceChart δ surface hgrade hJac hres))) :
    ∃ m : Marking K,
      (∀ v, Q.proj (m.over (RingHom.id K) v) = surface (moment.marking.symm (Q.proj v))) ∧
      ∀ (b : Vec K) (x y z : K),
        familyH (m.over (RingHom.id K) b) (m.fx (RingHom.id K) x)
          (m.fy (RingHom.id K) y) (m.fz (RingHom.id K) z) = m.s^8 * familyH b x y z := by
  let a := Q.actualCartanSurfaceChart δ surface hgrade hJac hres
  have hnear := Q.lifted_nearOrigin klm hh (moment.preserves a)
  obtain ⟨L, hL, hN⟩ := Q.derivative_nearOrigin hc (moment.scales a) hnear
  obtain ⟨s, p, ε, nz, sq, e⟩ := normalizer hN
  let m : Marking K := ⟨s, p, ε, nz, sq⟩
  have he (v : Vec K) : m.over (RingHom.id K) v = L v := by
    funext i
    obtain ⟨j, rfl⟩ := p.surjective i
    rw [Marking.over_apply]
    exact (e v j).symm
  refine ⟨m, ?_, ?_⟩
  · intro v
    rw [he v]
    exact hL v
  · intro b x y z
    exact m.identifies (RingHom.id K) b x y z

#print axioms actualCartanSurfaceChart_marking_nearOrigin
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.QuotientMap
