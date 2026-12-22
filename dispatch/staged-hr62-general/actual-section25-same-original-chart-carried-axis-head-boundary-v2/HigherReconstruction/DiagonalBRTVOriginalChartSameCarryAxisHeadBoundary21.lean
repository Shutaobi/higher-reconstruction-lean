import HigherReconstruction.DiagonalPaintGlobal
import HigherReconstruction.DiagonalGraphGenerator
import HigherReconstruction.DiagonalNilScalar
import HigherReconstruction.DiagonalTargetCreation

/-! The actual signed HH class of a right coordinate is pulled on the
already supplied original chart route. Every representative has a
degree-minus-one filler of its arity-zero head at the very left object
carried to the right printed point. This is not a null of the full
Hochschild cocycle, nor a statement about a reselected twisted object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open DiagonalPowerBoxes
open Table.Walk (Cycle)
universe u
variable {k I J : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {b : I → P k I} {T : Finset I} {b' : J → P k J} {U : Finset J}

theorem originalChartSameCarry_axisHeadBoundary21
    (C : Chart T b) (C' : Chart U b')
    (G : Route C.geometry C'.geometry) (V : C.geometry.Obj) (hV : G.carries V C'.Kpoint)
    (H : Hoch.Uniform.{u,u} k) (i : J) :
    let P₀ := H.panels.large
    let t := Cycle.fromCenter (C'.axis i)
    let β := (P₀.atCat C'.geometry).cls t
    let x := (P₀.trace G).result.op.run (-1) β
    (∃ c : Cycle C.geometry.dg 0, (P₀.atCat C.geometry).cls c = x) ∧
      ∀ c : Cycle C.geometry.dg 0, (P₀.atCat C.geometry).cls c = x →
        ∃ h : (C.geometry.dg.hom V V).X (-1),
          (C.geometry.dg.hom V V).d (-1) h = (c.jet.z V).val := by
  intro P₀ t β x
  let Q := P₀.atCat C.geometry
  let Q' := P₀.atCat C'.geometry
  have ht : Q'.reading.act β = t.jet.center :=
    Q'.reading.on_rep (⟨t⟩ : Q'.reading.Rep)
  have hj : t.jet.center = (C'.axis i).jet.center := by
    apply Table.Center.ext
    intro Y
    have hy : t.jet.z Y = (C'.axis i).z Y :=
      congrFun (Cycle.central_head (C'.axis i)) Y
    change Table.degreeZero (t.jet.z Y) = Table.degreeZero ((C'.axis i).z Y)
    exact congrArg (fun a : C'.geometry.dg.ZMap Y Y 0 => Table.degreeZero a) hy
  have hb : Q'.reading.act β = C'.acting (P₀:=C'.thick) i :=
    ht.trans (hj.trans (C'.axis_class i))
  have hr : (C'.acting (P₀:=C'.thick) i).val C'.Kpoint = 0 := by
    change
      (PointRecovery.Morita.scalar (algebraMap k (R k J)) C'.thick (MvPowerSeries.X i)).val
        C'.Kpoint = 0
    exact (PointRecovery.Morita.kills_iff _ _ _ _).mpr ⟨PointRecovery.kill C'.hb i⟩
  have hg : Q.reading.act x = G.center (C'.acting (P₀:=C'.thick) i) :=
    (P₀.action G β).trans (congrArg G.center hb)
  have hz : (Q.reading.act x).val V = 0 :=
    (congrArg (fun a : C.geometry.dg.Center => a.val V) hg).trans
      ((G.center_zero _ hV).mpr hr)
  refine ⟨Q.onto x, ?_⟩
  intro c hc
  have hread : (Q.reading.act (Q.cls c)).val V = Table.degreeZero (c.jet.z V) :=
    Q.reading.value (⟨c⟩ : Q.reading.Rep) V
  have hmap : (Q.reading.act (Q.cls c)).val V = (Q.reading.act x).val V :=
    congrArg (fun z : Q.groups.X (-1) => (Q.reading.act z).val V) hc
  exact PointRecovery.class_at_zero (D:=C.geometry.dg.hom V V) (c.jet.z V)
    (hread.symm.trans (hmap.trans hz))

#print axioms originalChartSameCarry_axisHeadBoundary21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
