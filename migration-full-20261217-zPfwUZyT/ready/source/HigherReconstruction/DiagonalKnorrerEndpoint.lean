import HigherReconstruction.DiagonalKnorrerEligible
import HigherReconstruction.DiagonalKnorrerSupport
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v w a d
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] {R : Type u} [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
namespace BRTV


namespace Hyperbolic
open PointRecovery.Morita.Z2

variable {I' : Type u} [Fintype I'] [DecidableEq I'] {G : P k I'}
    {m n : ℕ} {e : rings F m ≃ₐ[k] rings G n}
    {R' : Type u} [CommRing R'] [Algebra k R']
    {s : Fibre k R F} {s' : Fibre k R' G} {S : Singularity k R} {S' : Singularity k R'}

variable (P₀ : Periodicity k) (h : F ≠ 0) (h' : G ≠ 0)
    (sq : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (sq' : G ∈ IsLocalRing.maximalIdeal (P k I')^2)
    (E : Common e) (V : Orlov s S (ordinary F)) (V' : Orlov s' S' (ordinary G))

/-- The full dg Morita equivalence for the very perfect-module
enhancements chosen by the caller. -/
def full (P : PerfModel S.model) (Q : PerfModel S'.model) :
    OnPerfect S.model S'.model :=
  (compare_full P₀ h h' sq sq' E V V').onPerfect (singular_ready h sq V) P Q

variable [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R] [IsNoetherianRing R']
    {O O' : Type (u+1)} {L : Cat.{u} O} {L' : Cat.{u} O'}
    [Cat.Enriched k L] [Cat.Enriched k L']
    {K : O} {K' : O'} {Z : Cat.DG k L} {Z' : Cat.DG k L'}
    {η : Cat.Rep k R O} {η' : Cat.Rep k R' O'}

/-- The stable algebra isomorphism e need not identify the ambient
period, and we never ask a functor to take one residue object to the
other. Every possible image under the constructed full dg zigzag
generates precisely the target residue hull, and conversely. The
restriction to this hull gives dg Morita equivalence on independently
chosen perfect-module presentations of the supported categories. -/
theorem support (t : Presentation S Z K) (c : Z.ConeConvention) (g : η.Geometry L K)
    (t' : Presentation S' Z' K') (c' : Z'.ConeConvention) (g' : η'.Geometry L' K')
    (P : PerfModel S.supported) (Q : PerfModel S'.supported) :
    let r := compare_full P₀ h h' sq sq' E V V'
    (∀ x y, r.carries x y →
      (S.model.dg.Hull S.residue x ↔ S'.model.dg.Hull S'.residue y)) ∧
    (∀ y, r.carries S.residue y → S'.model.dg.Hull y = S'.model.dg.Hull S'.residue) ∧
    (∀ x, r.carries x S'.residue → S.model.dg.Hull x = S.model.dg.Hull S.residue) ∧
    ∃ p : OnPerfect S.supported S'.supported, p.left = P ∧ p.right = Q := by
  let a := finite_at_point s sq t c g
  let b := finite_at_point s' sq' t' c' g'
  let r := compare_full P₀ h h' sq sq' E V V'
  obtain ⟨u⟩ := on_hulls a b r
  exact ⟨fun _ _ => supported_iff a b r,fun _ => residue_generates a b r,
    fun _ => residue_generates b a r.symm,
    u.onPerfect (supported_ready h sq V) P Q,rfl,rfl⟩

#print axioms full
#print axioms support
#check support

end Hyperbolic
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
