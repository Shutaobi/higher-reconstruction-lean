import HigherReconstruction.DiagonalWalkMatrix
import HigherReconstruction.DiagonalSignedRelations

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open Table.Walk PointRecovery.Morita.Hoch
universe u v w
variable {k : Type u} [Field k] {U : DiagonalDGA.Algebra.{u,max u v} k}
    {S : Type w} {M : Table.{u,max u v,w} k S} {F : (Table.single U).Embedding M} {p : ℤ}
set_option maxHeartbeats 1200000

/-- For an arbitrary shifted degree the existing one-object Rel is
obtained by pulling the specified, actual graph homotopy. -/
theorem audit_signed_rel_pull (Q : Total F) {c e : Walk.Cycle M (p+1)}
    (h : TermsAt M (p-1+1)) (hm : Walk.Multilinear h)
    (hh : ∀ {x y : S} {n : ℤ} (v : Walk M x y) (d : v.deg+(p-1+1)=n),
      c.terms v (n:=n+1) (by omega) - e.terms v (n:=n+1) (by omega) =
      (M.hom x y).d n (h v d) - rhs h v (congrArg (·+1) d)) :
    Rel (p:=p) (Cycle.restrict Q c) (Cycle.restrict Q e) := by
  have fitH : Fits F (pull Q h) h := pull_fits Q h
  refine ⟨pull Q h,Fits.linear fitH Q hm,?_⟩
  intro x y n w d
  apply (Q x y (n+1)).injective
  simp only [map_sub]
  have hdeg : w.deg+(p+1)=n+1 := by omega
  have hc := (Cycle.restrict_eq Q c) w hdeg
  have he := (Cycle.restrict_eq Q e) w hdeg
  rw [hc,he,deriv_map F,fitH w d,Fits.map_rhs fitH w (congrArg (·+1) d)]
  exact hh (n:=n) (w.map F) (by rw [deg_map,d])

#print axioms audit_signed_rel_pull
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed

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
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table
open DiagonalBar.Paint.Signed Table.Walk
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} {p : ℤ} (C : Chart T b)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6200

/-- Use the very same original triangular graph and its original
homotopy on the two legs. The output is the existing Rel, at any
degree, on ordinary/reduced frames. -/
theorem audit_same_graph_signed_boundary
    {c e : Walk.Cycle (gluing C.smallEquivalence).dg (p+1)}
    (h : TermsAt (gluing C.smallEquivalence).dg (p-1+1))
    (hm : Walk.Multilinear h)
    (hh : ∀ {x y n} (v : Walk (gluing C.smallEquivalence).dg x y) (d : v.deg+(p-1+1)=n),
      c.terms v (n:=n+1) (by omega) - e.terms v (n:=n+1) (by omega) =
      ((gluing C.smallEquivalence).dg.hom x y).d n (h v d) - rhs h v (congrArg (·+1) d)) :
    Rel (p:=p) (Cycle.restrict (left_total C.smallArrow) c)
      (Cycle.restrict (left_total C.smallArrow) e) ∧
    Rel (p:=p) (Cycle.restrict (right_total C.smallArrow) c)
      (Cycle.restrict (right_total C.smallArrow) e) :=
  ⟨audit_signed_rel_pull (left_total C.smallArrow) h hm hh,
    audit_signed_rel_pull (right_total C.smallArrow) h hm hh⟩

#print axioms audit_same_graph_signed_boundary
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
