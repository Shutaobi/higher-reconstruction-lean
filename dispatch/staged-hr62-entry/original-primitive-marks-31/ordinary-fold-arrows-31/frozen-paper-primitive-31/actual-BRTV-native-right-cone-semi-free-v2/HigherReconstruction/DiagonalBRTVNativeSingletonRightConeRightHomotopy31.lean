import HigherReconstruction.DiagonalBRTVNativeSingletonRightCone31
import HigherReconstruction.DiagonalBRTVNativeSizedRightSingletonYoneda31
import HigherReconstruction.DiagonalBRTVNativeSizedRightClosedPost31
import HigherReconstruction.DiagonalBRTVRightTwoCellBoundaryDetect31

/-! Given the actual Test comparison, its test at the cone label
lifts the same actual unit. The lift gives a right homotopy inverse
of the actual module map, before any localization. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower DiagonalNativeSizedRight31 NativeSizedDGRight31
universe u
variable {k : Type u} [Field k] {S : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k S} {X Y Z : S}

private theorem nativeRight_liftAt31 {D E : Cochain.{u,u+1} k}
    (g : Chain D E) (hg : Quasi g) {i j : ℤ} (e : i+1=j)
    (y : E.X j) (hy : E.d j y = 0) :
    ∃ x : D.X j, D.d j x = 0 ∧ ∃ w : E.X i,
      g.app j x + twoCellDAt31 E e w = y := by
  subst j
  exact hg.lift i y hy

private theorem nativeRight_dAt_comm31 {D E : Cochain.{u,u+1} k}
    (g : Chain D E) {i j : ℤ} (e : i+1=j) (x : D.X i) :
    twoCellDAt31 E e (g.app i x) = g.app j (twoCellDAt31 D e x) := by
  subst j
  exact g.comm i x

abbrev Test.singletonRightClosedCompare31 (c : L.Test X Y Z) :
    (maps (singletonRightCone31 c.f) (singletonRightRep31 L Z)).X 0 :=
  closedMap c.singletonRightConeComparison31

theorem Test.singletonRightCone_rightHomotopy31 (c : L.Test X Y Z) (hc : c.represents) :
    ∃ g : (maps (singletonRightRep31 L Z) (singletonRightCone31 c.f)).X 0,
      (maps (singletonRightRep31 L Z) (singletonRightCone31 c.f)).d 0 g = 0 ∧
      ∃ H : (maps (singletonRightRep31 L Z) (singletonRightRep31 L Z)).X (-1),
        (maps (singletonRightRep31 L Z) (singletonRightRep31 L Z)).d (-1) H =
          times (zero_add (0:ℤ)) c.singletonRightClosedCompare31 g - one (singletonRightRep31 L Z) := by
  let C := singletonRightCone31 c.f
  let R := singletonRightRep31 L Z
  let q : Natural C R := c.singletonRightConeComparison31
  have hq : q.QuasiIso := c.singletonRightConeComparison_quasi_iff31.mpr hc
  let e0 : (-1:ℤ)+1=0 := by decide
  let idZ : (R.c Z).X 0 := L.id Z
  have hIdZ : (R.c Z).d 0 idZ = 0 := L.closed Z
  obtain ⟨v,hv,w,hw⟩ := nativeRight_liftAt31 (q.atObj Z) (hq Z) e0 idZ hIdZ
  let rowC := sizedRightRow31 L Z C
  let rowR := sizedRightRow31 L Z R
  let g : (maps R C).X 0 := rowC.app 0 v
  let H : (maps R R).X (-1) := rowR.app (-1) (-w)
  have hg : (maps R C).d 0 g = 0 :=
    (rowC.comm 0 v).trans ((congrArg (rowC.app (0+1)) hv).trans (map_zero _))
  have hδ : -(twoCellDAt31 (R.c Z) e0 w) = (q.atObj Z).app 0 v - idZ := by
    calc
      -(twoCellDAt31 (R.c Z) e0 w) =
          (q.atObj Z).app 0 v - ((q.atObj Z).app 0 v + twoCellDAt31 (R.c Z) e0 w) := by abel
      _ = _ := congrArg (fun e => (q.atObj Z).app 0 v - e) hw
  have hcomp : rowR.app 0 ((q.atObj Z).app 0 v) =
      times (zero_add (0:ℤ)) (closedMap q) g := by
    apply graded_ext
    intro U n t e f
    rw [closedPost_at31 q g U e f]
    change R.act (X:=U) (Y:=Z) 0 n t e f ((q.atObj Z).app 0 v) =
      (q.atObj U).app t (C.act (X:=U) (Y:=Z) 0 n t e f v)
    exact (q.natural (X:=U) (Y:=Z) 0 n t e f v).symm
  have hid : rowR.app 0 idZ = one R := sizedRight_preservesOne31 L Z
  refine ⟨g,hg,H,?_⟩
  change twoCellDAt31 (maps R R) e0 H = times (zero_add (0:ℤ)) (closedMap q) g - one R
  calc
    twoCellDAt31 (maps R R) e0 H = rowR.app 0 (twoCellDAt31 (R.c Z) e0 (-w)) :=
      nativeRight_dAt_comm31 rowR e0 (-w)
    _ = rowR.app 0 ((q.atObj Z).app 0 v - idZ) :=
      congrArg (rowR.app 0) ((map_neg (twoCellDAt31 (R.c Z) e0) w).trans hδ)
    _ = _ := (map_sub (rowR.app 0) _ _).trans (congrArg₂ (·-·) hcomp hid)

#print axioms Test.singletonRightCone_rightHomotopy31
end HigherReconstruction.PointRecovery.Morita.Table
end
