import HigherReconstruction.PeifferKnorrerStable

/-! # The existential converse on the chosen supported enhancements

The stable comparison on the common quotient uses the very ring
isomorphism constructed from the residual profile. There is no
comparison to an earlier supported equivalence, which is not an
argument of the theorem.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar BRTV BRTV.Hyperbolic PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
universe u
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

variable [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    {X : Singularity k R} {Y : Singularity k S}
    {O O' : Type (u+1)} {L : Cat.{u} O} {L' : Cat.{u} O'}
    [Cat.Enriched k L] [Cat.Enriched k L']
    {K : O} {K' : O'} {Z : Cat.DG k L} {Z' : Cat.DG k L'}
    {η : Cat.Rep k R O} {η' : Cat.Rep k S O'}

theorem supported_of_profile
    (roots : HHPrimitive.Block.RootCondition k)
    (odd : (E.split M).o.isSome = (F.split M).o.isSome) (c : E.ResidualContact F M)
    (P : PerfModel X.supported) (Q : PerfModel Y.supported)
    (period : Periodicity k)
    (A : Orlov (Fibre.ofEquiv E.coords) X (ordinary E.F))
    (B : Orlov (Fibre.ofEquiv F.coords) Y (ordinary F.F))
    (common : ∀ e : rings E.F (E.padLeft F M) ≃ₐ[k] rings F.F (E.padRight F M), Common e)
    (t : Presentation X Z K) (cn : Z.ConeConvention) (g : η.Geometry L K)
    (t' : Presentation Y Z' K') (cn' : Z'.ConeConvention) (g' : η'.Geometry L' K') :
    ∃ p : OnPerfect X.supported Y.supported, p.left = P ∧ p.right = Q := by
  obtain ⟨_, ⟨e⟩⟩ := E.original_stable F M roots odd c
  exact (BRTV.Hyperbolic.support period E.nz F.nz E.sing F.sing
    (common e) A B t cn g t' cn' g' P Q).2.2.2

#print axioms supported_of_profile
end HigherReconstruction.ResidueDual.Node.Chart.Equation

