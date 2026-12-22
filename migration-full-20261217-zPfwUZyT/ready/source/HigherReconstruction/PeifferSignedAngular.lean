import HigherReconstruction.PeifferAngularGround
import HigherReconstruction.DiagonalSignedRecovery
import HigherReconstruction.PeifferContactEquation

/-! # One residual comparison, from the chosen supported equivalence to fixed-ring contact -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
universe u v w z
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
variable {K : Type v} [Field K] [CharZero K] {A : Type w} {B : Type z}
    [Field A] [Field B]
    {T : Palette K ((E.split M).normalized.residual)}
    {S' : Palette K ((F.split M).normalized.residual)}
    (D : Family A T) (G : Family B S')
    {o : Labels (E.split M).normalized.residual} {W : ℕ}

open PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV

variable [IsLocalRing R] [IsLocalRing S]
    {X : Singularity k R} {Y : Singularity k S}

theorem read_signed
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : k, a*a = -1)
    (U : Singularity.Comparison (E.split M) (E.chart M) X)
    (V : Singularity.Comparison (F.split M) (F.chart M) Y)
    (H : Hoch.Standard.{u,u} k) (p : OnPerfect X.supported Y.supported) :
    E.ReadPoint F M := by
  refine (E.split M).recover_signed (F.split M) sq ?_ ?_ U V H p
  · rw [← E.moved M]
    exact fun h => E.nz ((E.move M).injective (h.trans (map_zero (E.move M)).symm))
  · rw [← F.moved M]
    exact fun h => F.nz ((F.move M).injective (h.trans (map_zero (F.move M)).symm))

include D G in
theorem residual_signed_of_read (ext : Universal k K)
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{u,u} k) (step : Crossing.{u,u} k)
    (cmp : Uniqueness.{v,max v u} K)
    (s : D.A4) (t : G.A4) (cos : Graph.COS41.{v,max v u} K)
    (Q : PolyComparison.Comparison T o W) (inj : Function.Injective Q.pi₀)
    (large : 3*((Fintype.card (E.split M).normalized.residual:ℤ)+1) < (W:ℤ))
    (dr : (E.split M).normalized.o.isSome = true →
      DRComponentInput K (E.split M).normalized.residual)
    (read : E.EndpointReads F M D G Q)
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : k, a*a = -1)
    (U : Singularity.Comparison (E.split M) (E.chart M) X)
    (V : Singularity.Comparison (F.split M) (F.chart M) Y)
    (H : Hoch.Standard.{u,u} k) (p : OnPerfect X.supported Y.supported) :
    E.ResidualContact F M :=
  E.graph_residual_of_read F M D G ext ch nul ex step cmp s t cos Q inj large dr read
    (E.read_signed F M sq U V H p)

include D G in
theorem profile_signed_of_read (ext : Universal k K)
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{u,u} k) (step : Crossing.{u,u} k)
    (cmp : Uniqueness.{v,max v u} K)
    (s : D.A4) (t : G.A4) (cos : Graph.COS41.{v,max v u} K)
    (Q : PolyComparison.Comparison T o W) (inj : Function.Injective Q.pi₀)
    (large : 3*((Fintype.card (E.split M).normalized.residual:ℤ)+1) < (W:ℤ))
    (dr : (E.split M).normalized.o.isSome = true →
      DRComponentInput K (E.split M).normalized.residual)
    (read : E.EndpointReads F M D G Q)
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : k, a*a = -1)
    (U : Singularity.Comparison (E.split M) (E.chart M) X)
    (V : Singularity.Comparison (F.split M) (F.chart M) Y)
    (H : Hoch.Standard.{u,u} k) (p : OnPerfect X.supported Y.supported) :
    Fintype.card (E.split M).normalized.residual =
        Fintype.card (F.split M).normalized.residual ∧
      (E.split M).o.isSome = (F.split M).o.isSome ∧ E.ResidualContact F M := by
  have r := E.read_signed F M sq U V H p
  exact ⟨r.1,r.2.1,E.graph_residual_of_read F M D G ext ch nul ex step cmp s t cos Q inj large dr read r⟩


omit [IsLocalRing R] [IsLocalRing S] in
/-- Return to the *original* equation, at equal hyperbolic rank.
This is not the geometric dimension-three `Equation.finish` and does
not require domains, regularity outside the point or Krull dimension. -/
theorem contact_of_profile
    (roots : HHPrimitive.Block.RootCondition k)
    (parity : (E.split M).o.isSome = (F.split M).o.isSome)
    (c : E.ResidualContact F M)
    (pairs : Fintype.card (E.pairIndex M) = Fintype.card (F.pairIndex M)) :
    Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S) := by
  have h := (E.split M).residual_contact.trans (Contact.trans c (F.split M).residual_contact.symm)
  have full := (E.split_contact M).trans
    (((E.split M).extend_contact (F.split M) roots parity h pairs).trans
      (F.split_contact M).symm)
  obtain ⟨e⟩ := full.quotient
  exact ⟨full,⟨(E.coords.trans e).trans F.coords.symm⟩⟩

#print axioms contact_of_profile

#print axioms profile_signed_of_read
#print axioms read_signed
#print axioms residual_signed_of_read
end HigherReconstruction.ResidueDual.Node.Chart.Equation

