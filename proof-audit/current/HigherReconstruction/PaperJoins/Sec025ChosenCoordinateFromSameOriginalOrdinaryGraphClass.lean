import HigherReconstruction.PaperJoins.Sec025NativeMulticolourWalkCurryToOrdinary
import HigherReconstruction.DiagonalPaintKeller

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25
open DiagonalWeights
universe u v w w'
variable {k : Type u} [Field k] {S : Type w} {T : Type w'}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,w'} k T} {r : ℤ}

private theorem degrees_map_here (F : L.Embedding M) {x y : S} (v : Walk L x y) :
    degrees (v.map F) = degrees v := by
  induction v with
  | nil => rfl
  | cons a t ih => rw [Walk.map_cons,degrees_cons,degrees_cons,ih]

/-- The actual ordinary pullback is evaluated on F(a₁),…,F(aₙ);
its output is brought back by the very same fully faithful cochain map. -/
theorem sameOrdinaryStrictRestriction25 (F : L.Embedding M) (q : Total F)
    (P : Product M r) (hp : OrdinaryClosed P) :
    ∃ (B : Product L r) (hb : OrdinaryClosed B),
      ordinaryToWalkCycle B hb = Cycle.restrict q (ordinaryToWalkCycle P hp) ∧
      ∀ {x y : S} {n : ℤ} (v : Walk L x y) (hv : v.deg+r=n),
        F.push x y n (terms B v hv) = terms P (v.map F) (by rw [Walk.deg_map,hv]) := by
  let c := ordinaryToWalkCycle P hp
  obtain ⟨B,hb,eb⟩ := actualCycle_from_ordinary25 (Cycle.restrict q c)
  refine ⟨B,hb,eb,?_⟩
  intro x y n v hv
  have hbv := congrArg (fun b : Walk.Cycle L r => F.push x y n (b.terms v hv)) eb
  have e := hbv.trans ((Cycle.restrict_eq q c) v hv)
  change F.push x y n (twist (signExp r (degrees v)) (terms B v hv)) =
    twist (signExp r (degrees (v.map F))) (terms P (v.map F) _) at e
  rw [twist_map,degrees_map_here] at e
  by_cases he : signExp r (degrees v)%2=0 <;> simpa [twist,he] using e
end HigherReconstruction.PointRecovery.Morita.Table.Walk.AmbientOrdinary25

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open FormalCoordinateErasure FormalSeriesPartial
open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open PointRecovery.Morita.Hoch
open Table.Graph Table.Walk Table.Walk.AmbientOrdinary25
universe u v
variable {k : Type u} {I I' : Type v} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {b : I → P k I} {b' : I' → P k I'} {T : Finset I} {T' : Finset I'}

namespace FirstJet.Chart
variable (C : FirstJet.Chart T b) (C' : FirstJet.Chart T' b')

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6200 in
/-- The representative chosen in the *existing* graph by inverse restriction
comes from one ordinary product-total cocycle. Its whole primitive-equivalence
class, restriction to the geometric side, two Taylor reads and both actions
are those of the given chart and route, not separately chosen. -/
theorem chosenCoordinate_oneOriginalOrdinaryGraphClass25
    (Pₛ : Panels.{u,max u v,(max u v)+1} k)
    (A : C.RawKeller Pₛ) (A' : C'.RawKeller Pₛ) (G : Route C.geometry C'.geometry)
    (W : Potential k T) (j : I') :
    let R := A.keller.point
    let D := A.keller.small
    let E := C.onGenerators C' R A'.keller.point (Pₛ.large.trace G)
    let β := R.lift.run (-1) (E.op (-1) (Vector.z b' j))
    let Q := A.keller.pair W
    let M := Pₛ.large.atCat (C.attached W)
    ∃ (P : Product (C.attached W).dg 0) (hp : OrdinaryClosed P),
      let c := ordinaryToWalkCycle P hp
      let y : Q.middle.Rep := (ULift.up c : M.reading.Rep)
      let z := Q.left y
      M.cls c = (Q.r.inv Q.graph_bij).run (-1) β ∧
      (∀ (B : Product (C.attached W).dg 0) (hb : OrdinaryClosed B),
        M.cls (ordinaryToWalkCycle B hb) = (Q.r.inv Q.graph_bij).run (-1) β ↔
        ∃ V : Product (C.attached W).dg (-1),
          ∀ {i l : (C.attached W).Obj} {n : ℤ} (w : Table.Walk (C.attached W).dg i l)
            (h : w.deg+(-1)=n), terms B w (n:=n+1) (by omega) -
              terms P w (n:=n+1) (by omega) = ordinaryDifferential (terms V) w h) ∧
      (Pₛ.large.atCat C.geometry).cls
        (Cycle.restrict (right_total (C.supportedPair C.supported W)) c) = β ∧
      (∃ (B : Product C.geometry.dg 0) (hb : OrdinaryClosed B),
        ordinaryToWalkCycle B hb = Cycle.restrict (right_total (C.supportedPair C.supported W)) c ∧
        ∀ {a t : C.geometry.Obj} {n : ℤ} (w : Table.Walk C.geometry.dg a t) (hw : w.deg+0=n),
          (Table.Graph.right (C.supportedPair C.supported W)).push a t n (terms B w hw) =
            terms P (w.map (Table.Graph.right (C.supportedPair C.supported W)))
              (by rw [Table.Walk.deg_map,hw])) ∧
      (∀ i : Bool, Terms.Along (C.colorAt W i) ((frame C.ad).Taylor (z.atObj i))
        (c.output (.inl i))) ∧
      (source C.ad).bar.cls (-1) (z.atObj false) = (D.adjust E).coordinate C j ∧
      ∀ i : Bool, (G.center (C'.acting j)).val ((C.supportedPair C.supported W).obj i) =
        (C.supportedPair C.supported W).mapH i i (C.evaluateTwo W z i) := by
  intro R D E β Q M
  obtain ⟨a,ha⟩ := M.onto ((Q.r.inv Q.graph_bij).run (-1) β)
  obtain ⟨P,hp,pa⟩ := actualCycle_from_ordinary25 a
  refine ⟨P,hp,?_⟩
  intro c y z
  have hc : M.cls c = (Q.r.inv Q.graph_bij).run (-1) β := (congrArg M.cls pa).trans ha
  have hy : Q.middle.classOf y = (Q.r.inv Q.graph_bij).run (-1) β := hc
  refine ⟨hc,?_,?_,?_,?_,?_,?_⟩
  · intro B hb
    rw [←hc]
    exact (M.exactness (ordinaryToWalkCycle B hb) c).trans
      (actualCohomologous_iff_ordinaryPrimitive25 B P hb hp)
  · calc
      _ = Q.r.run (-1) (Q.middle.classOf y) := ((C.pairRight Pₛ W).induces c).symm
      _ = β := by rw [hy,Q.r.after_inv]
  · exact sameOrdinaryStrictRestriction25 (Table.Graph.right (C.supportedPair C.supported W))
      (right_total (C.supportedPair C.supported W)) P hp
  · exact (C.pathPair Pₛ W A.reduced (C.pairRead W)).literalL y
  · calc
      _ = Q.l.run (-1) (Q.middle.classOf y) := (Q.toL y).symm
      _ = Q.atZero.run (-1) β := (congrArg (Q.l.run (-1)) hy).trans rfl
      _ = D.pull.run (-1) (R.run.run (-1) β) :=
        A.keller.compose W ⟨C.agreement W⟩ (C.color_full W) C.whole_full β
      _ = D.pull.run (-1) (E.op (-1) (Vector.z b' j)) := by
        change D.pull.run (-1) (R.run.run (-1)
          ((R.run.inv R.bijective).run (-1) (E.op (-1) (Vector.z b' j)))) = _
        rw [R.run.after_inv]
      _ = _ := (D.adjust_eq E (Vector.z b' j)).symm
  · intro i
    have e := Q.both y i
    rw [hy,Q.r.after_inv] at e
    change (R.character.act (E.op (-1) (Vector.z b' j))).val
      ((C.supportedPair C.supported W).obj i) = _ at e
    have nat := C.onGenerators_natural C' R A'.keller.point (Pₛ.large.trace G)
    rw [nat,A'.keller.point.character.scalar] at e
    exact e

#print axioms chosenCoordinate_oneOriginalOrdinaryGraphClass25
end FirstJet.Chart
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
