import D5ActualCartanCBHFiniteRootQuotient
import D5GeoActualCartanSurfaceLocalMarking

/-! The two actual sides of the frozen marking paragraph, with
one explicit named same-CBH-fibre compatibility. The chosen
signed marking on the surface and the genuine affine moment
parameters are tracked separately at the same b. -/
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

def actualCBHMomentSurfaceTransition : B ≃ B :=
  (Q.actualCBHMomentChart δ surface moment hMoment hSameCBHFibre).change
    (Q.actualCartanSurfaceChart δ surface hSurface hJac hres)

theorem actualCBHMomentSurfaceTransition_apply (p : B) :
    Q.actualCBHMomentSurfaceTransition δ surface moment hSurface hMoment hJac hres hSameCBHFibre p =
      surface (moment.symm p) := rfl

variable [TopologicalSpace K] [TopologicalSpace B] [T2Space B]
variable [ContinuousSMul K (Vec K)] [(𝓝[≠] (0 : K)).NeBot]

theorem actualCBHMomentSurface_marking_nearOrigin
    (hc : Continuous Q.proj) {hol : (B ≃ B) → Prop} (klm : Q.KLMNearOrigin hol)
    (hh : hol (Q.actualCBHMomentSurfaceTransition δ surface moment hSurface hMoment hJac hres hSameCBHFibre)) :
    ∃ m : Marking K,
      (∀ v, Q.proj (m.over (RingHom.id K) v) = surface (moment.symm (Q.proj v))) ∧
      (∀ b : Vec K, actualD5AffineMoment b none + Simples.momentDot b Simples.θ = 0) ∧
      ∀ (b : Vec K) (x y z : K),
        familyH (m.over (RingHom.id K) b) (m.fx (RingHom.id K) x)
          (m.fy (RingHom.id K) y) (m.fz (RingHom.id K) z) = m.s^8 * familyH b x y z := by
  obtain ⟨m, hm, hH⟩ := Q.actualCartanSurfaceChart_marking_nearOrigin δ surface hSurface hJac hres
    (Q.actualCBHMomentChart δ surface moment hMoment hSameCBHFibre) hc klm hh
  exact ⟨m, hm, fun b => actualD5AffineMoment_weightedTrace b, hH⟩

#print axioms actualCBHMomentSurfaceTransition_apply
#print axioms actualCBHMomentSurface_marking_nearOrigin
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.QuotientMap
