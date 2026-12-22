import D5ActualCartanCBHLocalMarkingTerminal
import D5GeoActualCartanDeformationFibrePointwiseIff

/-! The already selected local marking specifies all five literal
surface coefficients, independently of the representative of the
surface Weyl point. The external family and KLM inputs are unchanged. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.QuotientMap
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Filter Topology

universe u v w
variable {K : Type u} [Field K] [CharZero K]
variable {B : Type v} {U : Type w} (Q : QuotientMap K B)
variable (δ : K → U → U) (surface moment : U ≃ B)
variable (hSurface : ∀ s u, surface (δ s u) = Q.dilation s (surface u))
variable (hMoment : ∀ s u, moment (δ s u) = Q.dilation s (moment u))
variable (hJac : ∀ b : Vec K, ActualCartanRationalJacobianCriterion b)
variable (hres : ∀ (b : Vec K) (p : Ideal (ActualCartanFibreRing b)),
  p.IsMaximal → ActualCartanClosedResidue b p)
variable (hSameCBHFibre : ∀ u, Q.actualCBHFiniteRootAt (moment u) ↔
  Q.actualCartanSingularClosedAt (surface u))

variable [TopologicalSpace K] [TopologicalSpace B] [T2Space B]
variable [ContinuousSMul K (Vec K)] [(𝓝[≠] (0 : K)).NeBot]

theorem actualCBHMomentSurface_coefficients_nearOrigin
    (hc : Continuous Q.proj) {hol : (B ≃ B) → Prop} (klm : Q.KLMNearOrigin hol)
    (hh : hol (Q.actualCBHMomentSurfaceTransition δ surface moment hSurface hMoment hJac hres hSameCBHFibre)) :
    ∃ m : Marking K,
      (∀ b d : Vec K, Q.proj d = surface (moment.symm (Q.proj b)) ↔
        actualD5DeformationCoordinates d = actualD5DeformationCoordinates (m.over (RingHom.id K) b)) ∧
      ∀ (b : Vec K) (x y z : K),
        familyH (m.over (RingHom.id K) b) (m.fx (RingHom.id K) x)
          (m.fy (RingHom.id K) y) (m.fz (RingHom.id K) z) = m.s ^ 8 * familyH b x y z := by
  obtain ⟨m, hm, _, hH⟩ := Q.actualCBHMomentSurface_marking_nearOrigin
    δ surface moment hSurface hMoment hJac hres hSameCBHFibre hc klm hh
  refine ⟨m, ?_, hH⟩
  intro b d
  rw [← hm b]
  exact (Q.actualD5DeformationCoordinates_eq_iff_proj (b := d) (c := m.over (RingHom.id K) b)).symm

#print axioms actualCBHMomentSurface_coefficients_nearOrigin
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.QuotientMap
