import HigherReconstruction.PeifferCountPacket
/-! # External minimal comparison input, scoped only to the original field
Keller, "Introduction to A-infinity algebras and modules", §3.3 (minimal
models), §3.4 (composition), §3.7 (homotopy inverse). All input and output
dg algebras here are concrete ordinary/square residual endomorphism algebras,
with no requirement that the quasi-isomorphism mark the Laurent period.
No scalar extension or restriction occurs in either external premise.
-/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3600
variable {J : ℤ → Type} {e : Bool} {B : Type z} [Fintype B]

open PointRecovery.Morita

/-- Kadeishvili's existence over a field, in the displayed cohomology basis.
The labels are finite in each integer degree and are not a basis of the
power-series ring. We need no prescribed formula for the higher products. -/
def Existence (k I : Type*) [Field k] [Fintype I] : Prop :=
  ∀ (b : I → P k I) (e : Bool) (J : ℤ → Type) [∀ n, Fintype (J n)],
    (∀ n, H (HExt.model b e).c n ≃ₗ[k] (J n → k)) →
    ∃ (m : Ops k (Sigma J)) (hm : Minimal (susp J) m), HasMap e b m hm

/-- A strict dg quasi-isomorphism is invertible up to A-infinity homotopy.
By composing along the supplied strict dg path, an *existing* comparison
from a minimal source may be sent to the other endpoint. This premise is
only over k: no small model of any intermediate vertex is requested. -/
def Along (k : Type u) (I B : Type w) [Field k] [Fintype I] [Fintype B] : Prop :=
  ∀ (b : I → P k I) (c : B → P k B) (e : Bool),
    Zigzag (HExt.model b e) (HExt.model c e) →
    ∀ (J : ℤ → Type) [∀ n, Fintype (J n)] (m : Ops k (Sigma J))
      (hm : Minimal (susp J) m), HasMap e b m hm → HasMap e c m hm

theorem original {B : Type w} [Fintype B] {b : I → P k I} {c : B → P k B}
    (exists_model : Existence k I) (inverse_compose : Along k I B)
    (db : HExt.Deep b) (z : Zigzag (HExt.model b e) (HExt.model c e)) :
    Common (Coord I e) e b c := by
  obtain ⟨m,hm,p⟩ := exists_model b e (Coord I e) (coords db.clean e)
  exact ⟨m,hm,p,inverse_compose b c e z (Coord I e) m hm p⟩

/-- Produce *one* packet over a countable field whose left and right
equations, splittings, and validity lift via the specified inclusion and
every field embedding. No statement about a path of dg algebras over the
small field appears in this conclusion. -/
theorem field_model {B : Type w} [Fintype B]
    {f : P k I} {g : P k B} {b : I → P k I} {c : B → P k B}
    (exists_model : Existence k I) (inverse_compose : Along k I B)
    (sp : Splits f b) (d : HExt.Deep b) (sq : Splits g c) (a : HExt.Deep c)
    (z : Zigzag (HExt.model b e) (HExt.model c e)) :
    ∃ L : Subfield k, Countable L ∧ ∃ D : Packet L I B e (Coord I e),
      D.Valid ∧ MvPowerSeries.map L.subtype D.left.f = f ∧ columns L.subtype D.left.b = b ∧
      MvPowerSeries.map L.subtype D.right.f = g ∧ columns L.subtype D.right.b = c := by
  obtain ⟨Y,hf,hb,hg,hc,hY⟩ := (original exists_model inverse_compose d z).packet sp d sq a
  obtain ⟨L,hL,D,rfl,hD⟩ := Y.descend hY
  exact ⟨L,hL,D,hD,hf,hb,hg,hc⟩

#print axioms original
#print axioms field_model

end HigherReconstruction.ContactDescent.Small

