import HigherReconstruction.DiagonalWalkMatrix

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w s
variable {k : Type u} [Field k] {S : Type w} {T : Type s}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T} {F : L.Embedding M}
set_option maxHeartbeats 1200000

/-- The same actual boundary witness pulled back termwise to the given
full dg subcategory. This does not use a Hochschild panel or its transfer. -/
theorem audit_pull_boundary_formula (q : Total F) {c e : Walk.Cycle M 0} (h : TermsAt M (-1))
    (hh : ∀ {x y : T} {n : ℤ} (v : Walk M x y) (p : v.deg + (-1) = n),
      c.terms v (n:=n+1) (by omega) - e.terms v (n:=n+1) (by omega) =
        (M.hom x y).d n (h v p) - rhs h v (congrArg (·+1) p))
    {x y : S} {n : ℤ} (v : Walk L x y) (p : v.deg + (-1) = n) :
    (Cycle.restrict q c).terms v (n:=n+1) (by omega) -
      (Cycle.restrict q e).terms v (n:=n+1) (by omega) =
    (L.hom x y).d n (pull q h v p) - rhs (pull q h) v (congrArg (·+1) p) := by
  apply (q x y (n+1)).injective
  simp only [map_sub]
  have hc := (Cycle.restrict_eq q c) (n:=n+1) v (by omega)
  have he := (Cycle.restrict_eq q e) (n:=n+1) v (by omega)
  rw [hc, he, deriv_map F, (pull_fits q h) v p,
    (pull_fits q h).map_rhs v (congrArg (·+1) p)]
  exact hh (n:=n) (v.map F) (by rw [deg_map,p])

theorem audit_pull_cohomologous (q : Total F) {c e : Walk.Cycle M 0}
    (cob : Cohomologous c e) :
    Cohomologous (Cycle.restrict q c) (Cycle.restrict q e) := by
  obtain ⟨h,hl,hh⟩ := cob
  exact ⟨pull q h, (pull_fits q h).linear q hl, audit_pull_boundary_formula q h hh⟩

/-- The raw boundary quotient, using the original Walk relation. It
does not assign vector operations or assert bijectivity of restriction. -/
abbrev AuditZeroQuot (L : Table.{u,v,w} k S) :=
  Quot (fun c e : Walk.Cycle L 0 => Cohomologous c e)

def audit_walk_restrict_quotient (q : Total F) :
    AuditZeroQuot M → AuditZeroQuot L :=
  Quot.lift (fun c : Walk.Cycle M 0 => (Quot.mk _ (Cycle.restrict q c) : AuditZeroQuot L))
    (fun _ _ cob => Quot.sound (audit_pull_cohomologous q cob))

theorem audit_walk_restrict_quotient_mk (q : Total F) (c : Walk.Cycle M 0) :
    audit_walk_restrict_quotient q (Quot.mk _ c) = Quot.mk _ (Cycle.restrict q c) := rfl

#print axioms audit_pull_boundary_formula
#print axioms audit_pull_cohomologous
#print axioms audit_walk_restrict_quotient_mk
end HigherReconstruction.PointRecovery.Morita.Table.Walk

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
open Table.Walk Table.Graph
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] {b : I → P k I} {T : Finset I}
  (C : Chart T b)
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200

theorem audit_generator_walk_boundary {x y : HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle C.geometry.dg 0}
    (h : Cohomologous x y) :
    Cohomologous (Cycle.restrict C.whole_total x) (Cycle.restrict C.whole_total y) :=
  audit_pull_cohomologous C.whole_total h

theorem audit_left_graph_walk_boundary {x y : HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle (gluing C.smallEquivalence).dg 0}
    (h : Cohomologous x y) :
    Cohomologous (Cycle.restrict (left_total C.smallArrow) x)
      (Cycle.restrict (left_total C.smallArrow) y) :=
  audit_pull_cohomologous (left_total C.smallArrow) h

theorem audit_right_graph_walk_boundary {x y : HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle (gluing C.smallEquivalence).dg 0}
    (h : Cohomologous x y) :
    Cohomologous (Cycle.restrict (right_total C.smallArrow) x)
      (Cycle.restrict (right_total C.smallArrow) y) :=
  audit_pull_cohomologous (right_total C.smallArrow) h

theorem audit_mixed_graph_walk_boundary (W : Potential k T)
    {x y : HigherReconstruction.PointRecovery.Morita.Table.Walk.Cycle (glue (C.supportedPair C.supported W)) 0} (h : Cohomologous x y) :
    Cohomologous (Cycle.restrict (C.graph_full W) x) (Cycle.restrict (C.graph_full W) y) :=
  audit_pull_cohomologous (C.graph_full W) h

#print axioms audit_generator_walk_boundary
#print axioms audit_left_graph_walk_boundary
#print axioms audit_right_graph_walk_boundary
#print axioms audit_mixed_graph_walk_boundary
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
