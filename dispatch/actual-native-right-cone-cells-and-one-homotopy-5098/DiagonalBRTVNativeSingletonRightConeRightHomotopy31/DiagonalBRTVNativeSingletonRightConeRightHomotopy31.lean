import HigherReconstruction.DiagonalBRTVNativeSingletonRightCone31
import HigherReconstruction.DiagonalBRTVNativeSizedRightSingletonYoneda31
import HigherReconstruction.DiagonalBRTVNativeSizedRightClosedPost31

/-! Given the actual Test comparison, its test at the cone label
lifts the same actual unit. The lift gives a right homotopy inverse
of the actual module map, before any localization. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower DiagonalNativeSizedRight31 NativeSizedDGRight31
universe u
variable {k : Type u} [Field k] {S : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k S} {X Y Z : S}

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
  obtain ⟨v,hv,w,hw⟩ := (hq Z).lift (-1) (L.id Z) (L.closed Z)
  let rowC := sizedRightRow31 L Z C
  let rowR := sizedRightRow31 L Z R
  let g : (maps R C).X 0 := rowC.app 0 v
  let H : (maps R R).X (-1) := rowR.app (-1) (-w)
  have hg : (maps R C).d 0 g = 0 :=
    (rowC.comm 0 v).trans ((congrArg (rowC.app 1) hv).trans (map_zero _))
  have hδ : -(R.c Z).d (-1) w = (q.atObj Z).app 0 v - L.id Z := by
    calc
      -(R.c Z).d (-1) w =
          (q.atObj Z).app 0 v - ((q.atObj Z).app 0 v + (R.c Z).d (-1) w) := by abel
      _ = _ := congrArg (fun e => (q.atObj Z).app 0 v - e) hw
  have hcomp : rowR.app 0 ((q.atObj Z).app 0 v) =
      times (zero_add (0:ℤ)) (closedMap q) g := by
    apply graded_ext
    intro U n t e f
    rw [closedPost_at31 q g U e f]
    change R.act (X:=U) (Y:=Z) 0 n t e f ((q.atObj Z).app 0 v) =
      (q.atObj U).app t (C.act (X:=U) (Y:=Z) 0 n t e f v)
    exact (q.natural (X:=U) (Y:=Z) 0 n t e f v).symm
  have hid : rowR.app 0 (L.id Z) = one R := sizedRight_preservesOne31 L Z
  refine ⟨g,hg,H,?_⟩
  change (maps R R).d (-1) H = times (zero_add (0:ℤ)) (closedMap q) g - one R
  calc
    (maps R R).d (-1) H = rowR.app 0 (-(R.c Z).d (-1) w) := by
      change (maps R R).d (-1) (rowR.app (-1) (-w)) = _
      rw [rowR.comm,map_neg]
    _ = _ := by rw [hδ,map_sub,hcomp,hid]

#print axioms Test.singletonRightCone_rightHomotopy31
end HigherReconstruction.PointRecovery.Morita.Table
end
