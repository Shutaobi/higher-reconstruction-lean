import HigherReconstruction.DiagonalBRTVLiteralNativeNullAtScalarBoundary21
import HigherReconstruction.DiagonalPaintAtlas

/-! Recover the coordinate zero on the exact source twist from the
already selected right probe, using its native coordinate primitive.
This is the direction needed after the same chosen W,V have been
retained by the original given-Perf route. No existential W or V is
chosen here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart

open FormalDiagonalHessian DiagonalMixed DiagonalRight DiagonalTower DiagonalEnriched DiagonalClasses
  PointRecovery.Morita

universe u v

private theorem fixedTwist_cls_zero_of_minusOne21 {Λ : Type u} [CommRing Λ]
    {D : Cochain.{u,v} Λ} (c : DiagonalClasses.cycles D 0)
    (a : D.X (-1)) (ha : D.d (-1) a = c.val) : DiagonalClasses.cls D 0 c = 0 := by
  apply (Submodule.Quotient.mk_eq_zero (DiagonalClasses.exacts D 0)).mpr
  change c.val ∈ DiagonalEnriched.boundaries D 0
  have hb := DiagonalEnriched.boundary_at (D:=D) (n:=(-1 : ℤ))
  norm_num at hb
  exact (hb c.val).mpr ⟨a,ha⟩

variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {b : I → P k I} {T : Finset I} {b' : J → P k J} {U : Finset J}

theorem originalChart_fixedTwistAxis_of_carriedNullAt21
    (C : Chart T b) (C' : Chart U b') (G : Route C.geometry C'.geometry)
    (W : Potential k T) (V : C'.geometry.Obj)
    (hGV : G.carries (⟨C.twist W,C.twist_in_thick W⟩ : C.geometry.Obj) V)
    (hV : PointRecovery.NullAt V.val) (j : J) :
    (G.center (C'.acting (P₀:=C'.thick) j)).val
        ((C.supportedPair C.supported W).obj true) = 0 ∧
    ∃ H₁ : (C'.geometry.dg.hom V V).X (-1),
      (C'.geometry.dg.hom V V).d (-1) H₁ =
        (scalarCycle (algebraMap k (DiagonalPowerBoxes.R k J)) C'.thick
          (MvPowerSeries.X j) V).val := by
  let D := C'.geometry.dg.hom V V
  let c : DiagonalClasses.cycles D 0 :=
    scalarCycle (algebraMap k (DiagonalPowerBoxes.R k J)) C'.thick
      (MvPowerSeries.X j) V
  obtain ⟨u,hu⟩ := Z2.probeNullAt_coordinatePrimitive21 V.val hV j
  have hD : D.d (-1) u = c.val := hu
  have hTarget : (C'.acting (P₀:=C'.thick) j).val V = 0 := by
    change DiagonalClasses.cls D 0 c = 0
    exact fixedTwist_cls_zero_of_minusOne21 (D:=D) c u hD
  let XW := (C.supportedPair C.supported W).obj true
  have hX : XW = (⟨C.twist W,C.twist_in_thick W⟩ : C.geometry.Obj) :=
    Subtype.ext rfl
  have hCarry : G.carries XW V :=
    Eq.mpr (congrArg (fun x : C.geometry.Obj => G.carries x V) hX) hGV
  exact ⟨(G.center_zero (C'.acting (P₀:=C'.thick) j) hCarry).mpr hTarget,⟨u,hD⟩⟩

#print axioms originalChart_fixedTwistAxis_of_carriedNullAt21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
