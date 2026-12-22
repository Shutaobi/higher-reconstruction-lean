import HigherReconstruction.PeifferNodeJacobian
import HigherReconstruction.PeifferNodeRestricted

/-! # Residual dimension alone suffices in the node case

The supported point categories are used only to count the surviving variables.
No family of jet contacts, HKR comparison or power-series identity is assumed.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Residual.Partner
open FiniteQuotient IsLocalRing Recognition.Periodic
universe u
variable {k S G : Type u} [Field k] [NeZero (2:k)] [CommRing S] [Algebra k S]
  [IsLocalRing S] [IsNoetherianRing S]
  [AddCommGroup G] [Module k G] [Module S G] [IsScalarTower k S G] [Module.Finite S G]
  (t : Partner k S) (c : Corner S G) (θ : c.A k ≃ₐ[k] O k)
  (res : Function.Surjective (algebraMap k (S ⧸ maximalIdeal S)))
  (mcm : Depth.AtLeast S G 3)
include θ res mcm

theorem support_zero (r : split.residual = t.β.residual) : t.h r = 0 :=
  Sing.residual_support (t.chart r (same t.β t.dim r)) c mcm θ res

theorem support_match (r : split.residual = t.β.residual) : t.Compared :=
  ⟨r,suffices_zero (t.support_zero c θ res mcm r)⟩

theorem count_recovers (r : split.residual = t.β.residual) :
    t.β = split ∧ t.h r = 0 ∧ Nonempty (Surface k ≃ₐ[k] S) :=
  ⟨same t.β t.dim r,t.support_zero c θ res mcm r,
    (t.match_result (t.support_match c θ res mcm r)).2.2⟩

#print axioms support_zero
#print axioms count_recovers
end HigherReconstruction.ResidueDual.Node.Residual.Partner

