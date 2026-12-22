import D5GeoActualCartanQuotientStalk
import HigherReconstruction.D5GeoCharts

/-! The existing KLM Chart accepts the actual literal surface
singular-fibre predicate. Only the graded marking equivalence is
still analytic data on this side; surface-side discriminant
compatibility is supplied by the actual closed-stalk theorem. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.QuotientMap
universe u v w
variable {K : Type u} [Field K] [CharZero K]
variable {B : Type v} {U : Type w} (Q : QuotientMap K B)

def actualCartanSurfaceChart (δ : K → U → U) (surface : U ≃ B)
    (hgrade : ∀ s u, surface (δ s u) = Q.dilation s (surface u))
    (hJac : ∀ b : Vec K, ActualCartanRationalJacobianCriterion b)
    (hres : ∀ (b : Vec K) (p : Ideal (ActualCartanFibreRing b)),
      p.IsMaximal → ActualCartanClosedResidue b p) :
    Chart Q δ (fun u => Q.actualCartanSingularClosedAt (surface u)) where
  marking := surface
  graded := hgrade
  locus := fun u => (Q.actualCartanSingularClosedAt_iff_disc hJac hres (surface u)).symm

theorem actualCartanSurfaceChart_transition_preserves (δ : K → U → U) (surface : U ≃ B)
    (hgrade : ∀ s u, surface (δ s u) = Q.dilation s (surface u))
    (hJac : ∀ b : Vec K, ActualCartanRationalJacobianCriterion b)
    (hres : ∀ (b : Vec K) (p : Ideal (ActualCartanFibreRing b)),
      p.IsMaximal → ActualCartanClosedResidue b p)
    (moment : Chart Q δ (fun u => Q.actualCartanSingularClosedAt (surface u))) (p : B) :
    Q.disc (moment.change (Q.actualCartanSurfaceChart δ surface hgrade hJac hres) p) ↔ Q.disc p :=
  moment.preserves (Q.actualCartanSurfaceChart δ surface hgrade hJac hres) p

#print axioms actualCartanSurfaceChart
#print axioms actualCartanSurfaceChart_transition_preserves
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.QuotientMap
