import HigherReconstruction.PeifferKnorrerSupport
import HigherReconstruction.DiagonalSelectedTwActual

/-! The two original padded presentations of one specified quotient.
Only the middle model is provided by the given geometric input. The
endpoint Orlov maps and perfect presentations are kept literally. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar BRTV BRTV.Hyperbolic PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)

variable {k I J R S : Type} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S]
  (E : Equation k I R) (F : Equation k J S)

theorem common_on_original_padded_of_charts21
    (charts : Split.GeometricAt k)
    {m n : ℕ} (e : rings E.F m ≃ₐ[k] rings F.F n) : Nonempty (Common e) := by
  have zm := iterate_nz E.nz m
  have zn := iterate_nz F.nz n
  have dm := iterate_sq E.sing m
  have dn := iterate_sq F.sing n
  letI : IsLocalRing (rings E.F m) := Split.quotient_local _ dm
  obtain ⟨U,bs⟩ := charts _ zm dm
  let leftRead : rings E.F m ≃ₐ[k] rings E.F m := AlgEquiv.refl
  exact ⟨⟨U,(bs _ zm dm leftRead).some.orlov,(bs _ zn dn e).some.orlov⟩⟩

variable [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  {X : Singularity k R} {Y : Singularity k S}
  {O O' : Type 1} {L : Cat.{0} O} {L' : Cat.{0} O'}
  [Cat.Enriched k L] [Cat.Enriched k L']
  {K : O} {K' : O'} {Z : Cat.DG k L} {Z' : Cat.DG k L'}
  {η : Cat.Rep k R O} {η' : Cat.Rep k S O'}

theorem supported_on_original_padded_of_charts21
    (charts : Split.GeometricAt k)
    {m n : ℕ} (e : rings E.F m ≃ₐ[k] rings F.F n)
    (P : PerfModel X.supported) (Q : PerfModel Y.supported)
    (period : Periodicity k)
    (A : Orlov (Fibre.ofEquiv E.coords) X (ordinary E.F))
    (B : Orlov (Fibre.ofEquiv F.coords) Y (ordinary F.F))
    (t : Presentation X Z K) (cn : Z.ConeConvention) (g : η.Geometry L K)
    (t' : Presentation Y Z' K') (cn' : Z'.ConeConvention) (g' : η'.Geometry L' K') :
    ∃ p : OnPerfect X.supported Y.supported, p.left = P ∧ p.right = Q := by
  obtain ⟨middle⟩ := common_on_original_padded_of_charts21 E F charts e
  exact (BRTV.Hyperbolic.support period E.nz F.nz E.sing F.sing
    middle A B t cn g t' cn' g' P Q).2.2.2

#print axioms common_on_original_padded_of_charts21
#print axioms supported_on_original_padded_of_charts21
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
