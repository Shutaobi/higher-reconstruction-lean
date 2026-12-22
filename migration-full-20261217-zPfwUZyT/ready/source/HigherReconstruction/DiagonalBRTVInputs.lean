import HigherReconstruction.DiagonalBRTVQuotientModel
import HigherReconstruction.DiagonalBRTVPV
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


variable [IsLocalRing R]
    {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
    {s : Fibre k R F} {b : I → P k I}

/-!
BRTV, J. Éc. polytech. Math. 5 (2018), doi:10.5802/jep.81.

* Context 2.1 and Definition 2.2: take A=P, X=S=Spec(P); the scheme
  is not Spf(P) and finite type is over P, not the ground field k.
  The structural map X→S is the identity. This does not assert that
  the graph section X→A¹_S is flat (the extra property in Def. 2.3).
* Th. 2.49(2) uses the non-zero-divisor criterion; Rem. 2.50 identifies
  the derived zero fibre with the ordinary one under this condition.
  The regular base has trivial singularity category, so the relative
  kernel of Def. 2.23 is the ordinary idempotent-completed one.
* Th. 2.49(3) is an equivalence of idempotent-complete A[u,u⁻¹]-linear
  dg categories. We use only a chosen small model of the underlying
  k-linear equivalence (restriction of scalars). This says nothing
  about the given equivalence between different rings preserving u.
  No completed tensor product over k, formal scheme, or continuity
  hypothesis on Hochschild cochains is inferred.
* The selected presentations, realization as a dg zigzag, compatibility
  with cokernel, split completeness of raw factorizations and exactness
  for the indicated triangulations are visible data; they do NOT follow
  syntactically from the Projection and Matrices interfaces.
-/

/-- Chosen model of the (completed under summands) singularity
category, with its coherent module functor on H⁰. -/
structure Singularity (k R : Type u) [Field k] [CommRing R] [Algebra k R] where
  model : Category.{u,u,u+1} k
  coh : Projection R model

variable {S : Singularity k R} {M : Matrices F}

/-- External input: BRTV Th. 2.49(2),(3) for a *specified* fibre
and the specified presentations, after restricting scalars to k and
choosing a zigzag. It is deliberately not a quantification asserting
that arbitrary tables are the models in that theorem. -/
structure Orlov (s : Fibre k R F) (S : Singularity k R) (M : Matrices F) where
  forward : Affine F → Route S.model M.model

/-- Normalization on H⁰, using only actual finite module cokernels:
the comparison inverse to Orlov's coker(d₁), cf. BRTV proof of 2.49.
This is separate from the mere existence of an equivalence. -/
def Orlov.Coker (O : Orlov s S M) : Prop :=
  ∀ (a : Affine F) (V : (free F).Obj),
    (O.forward a).carries (S.coh.atModule (s.cokernel V)) (M.includeFree.obj V)

/-- External PV Prop. 2.3.1 for this given presentation and its
regular sequence of coordinates. The map is exactly (2.19), not
the proposition that some object happens to generate the category. -/
def Koszul (s : Fibre k R F) (S : Singularity k R) : Prop :=
  ∀ (_ : Parameters k I) (_ : F ≠ 0)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (b : I → P k I) (hb : Splits F b),
    S.model.dg.Invertible (S.coh.fromMap (M:=s.cokernel (point hb)) (N:=Coh.residue R)
      (s.comparison h hb))

/-- Ordinary singularity enhancement compared to the singularity
model used by BRTV. The mark is the quotient R/m_R, not just an
object with endomorphism ring of the same dimension. -/
structure Presentation (S : Singularity k R) (Z : Cat.DG k L) (K : O) where
  identify : Route Z.world.enhancement S.model
  residue : identify.carries K (S.coh.atModule (Coh.residue R))

#print axioms Orlov.Coker
#print axioms Koszul
#print axioms Presentation.residue
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
