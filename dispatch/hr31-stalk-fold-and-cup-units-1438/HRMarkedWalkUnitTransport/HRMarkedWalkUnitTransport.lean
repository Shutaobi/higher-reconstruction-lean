import HigherReconstruction.DiagonalWalkMatrix
import HigherReconstruction.DiagonalPaintIdentity

/-!
# Literal identity cochain on the actual marked graph

The external Keller model, if realized on these signed Walk cochains,
uses for each category D the same objects and homs D.dg and the
product-total complex of Keller §4.2. In shifted degree p its class
map is on Walk.Cycle D.dg (p+1); equality is the actual boundary
equation via a homotopy in ordinary degree p. Degree p = -1 is the
existing selected model's cls. Its distinguished class is the class of the
empty-word identity family below, not an arbitrary element stable
under the abstract transfers. The bracket is the given signed
commutator on classes in this same model.

For each actual full inclusion F with Total q the full graded
representative condition is r_p(class_D c) =
class_C(Cycle.restrict q c), for c : Walk.Cycle D.dg (p+1), keeping
the actual cochain representative. This is the restriction of §4.3
and specializes to FullMap.induces at p = -1.

For C.smallEquivalence this same model on gluing C.smallEquivalence
is the source of both restrictions (C.leftSmall P₀ and C.rightSmall P₀).
The target models are P₀.small.atCat on solo (algebra C.ad) and
solo (ordinaryAlgebra b), respectively. Its two Keller bijectivity
results are qL/qR on those same restrictions, not auxiliary groups.
The actual C.atGenerator P₀ instead restricts P₀.large.atCat C.geometry
to that same ordinary target, with C.whole_total and the actual
C.thick generation hypothesis for C.DenseInvariance. More generally
Panels.quasi uses the right leg of attach on the same large models.
Keller §§4.5–4.6 supply comparison for the canonical cochain models.
The proofs below verify the literal unit specialization, not the
construction of those cohomology models or the comparison theorem.
-/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} {F : L.Embedding M}

def auditUnitFamily (L : Table.{u,v,w} k S) : L.Strict where
  z x := ⟨L.id x,L.closed x⟩
  commute a := (L.unit a).1.trans (L.unit a).2.symm

def auditUnitCycle (L : Table.{u,v,w} k S) : Walk.Cycle L 0 :=
  Cycle.fromCenter (auditUnitFamily L)

theorem audit_unit_fits (F : L.Embedding M) :
    Fits F (auditUnitCycle L).terms (auditUnitCycle M).terms := by
  intro x y n w h
  cases w with
  | nil =>
    have hn : n = 0 := by simpa only [deg_nil,add_zero] using h.symm
    subst n
    change F.push _ _ 0 (L.id _) = M.id (F.obj _)
    exact F.arrow.one _
  | cons a w =>
    simp only [auditUnitCycle,Cycle.fromCenter,map_cons,constant_cons,map_zero]

private theorem cycle_eq_of_terms {r : ℤ} {c d : Walk.Cycle L r}
    (h : c.terms = d.terms) : c = d := by
  rcases c with ⟨a,ha,ca⟩
  rcases d with ⟨b,hb,cb⟩
  change a = b at h
  cases h
  rfl

/-- The literal identity on objects, including its zero value on
every nonempty walk, not merely its empty-word class. -/
theorem audit_restrict_unit_cycle (Q : Total F) :
    Cycle.restrict Q (auditUnitCycle M) = auditUnitCycle L := by
  apply cycle_eq_of_terms
  funext x y n w h
  apply (Q x y n).injective
  exact ((Cycle.restrict_eq Q (auditUnitCycle M)) w h).trans ((audit_unit_fits F) w h).symm

theorem audit_single_unit_cycle (U : DiagonalDGA.Algebra.{u,v} k) :
    auditUnitCycle (Table.single U) = Cycle.fromCenter
      (HigherReconstruction.Characteristic.DiagonalBar.Paint.MonoObject.strictUnit U) := rfl

#print axioms audit_unit_fits
#print axioms audit_restrict_unit_cycle
#print axioms audit_single_unit_cycle
end HigherReconstruction.PointRecovery.Morita.Table.Walk

namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk
universe u v w s r t
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} {F : L.Embedding M}

def auditUnitNormalized (P : Model.{u,v,w,r} L) : Prop :=
  P.groups.one = P.cls (auditUnitCycle L)

variable {Q : Total F} {P₀ : Model.{u,v,w,r} L} {P₁ : Model.{u,v,s,t} M}

theorem audit_unit_class_restrict (H : FullMap F Q P₀ P₁) :
    H.run.run (-1) (P₁.cls (auditUnitCycle M)) = P₀.cls (auditUnitCycle L) := by
  rw [H.induces,audit_restrict_unit_cycle Q]

/-- A one-object normalization can propagate across a bijective
restriction, but the existence of that restriction is not itself
an anchor for the normalization on either endpoint. -/
theorem audit_unit_normalized_iff (H : FullMap F Q P₀ P₁) (bij : H.run.Bij) :
    auditUnitNormalized P₁ ↔ auditUnitNormalized P₀ := by
  change P₁.groups.one = P₁.cls (auditUnitCycle M) ↔
    P₀.groups.one = P₀.cls (auditUnitCycle L)
  constructor
  · intro h
    exact H.run.one.symm.trans
      ((congrArg (H.run.run (-1)) h).trans (audit_unit_class_restrict H))
  · intro h
    apply (bij (-1)).injective
    exact H.run.one.trans (h.trans (audit_unit_class_restrict H).symm)

#print axioms audit_unit_class_restrict
#print axioms audit_unit_normalized_iff
end HigherReconstruction.PointRecovery.Morita.Hoch

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {b : I → P k I} {T : Finset I}
  (C : Chart T b) (P₀ : Panels.{u,max u v,(max u v)+1} k)
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200

theorem audit_matrix_units_iff :
    auditUnitNormalized (P₀.small.atCat (solo (algebra C.ad))) ↔
    auditUnitNormalized (P₀.small.atCat (solo (ordinaryAlgebra b))) :=
  (audit_unit_normalized_iff (C.leftSmall P₀) (P₀.small.qL C.smallEquivalence)).symm.trans
    (audit_unit_normalized_iff (C.rightSmall P₀) (P₀.small.qR C.smallEquivalence))

theorem audit_generator_units_iff (D : C.DenseInvariance P₀) :
    auditUnitNormalized (P₀.large.atCat C.geometry) ↔
    auditUnitNormalized (P₀.small.atCat (solo (ordinaryAlgebra b))) :=
  audit_unit_normalized_iff (C.atGenerator P₀) (D fun x => x.property)

#print axioms audit_matrix_units_iff
#print axioms audit_generator_units_iff
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
