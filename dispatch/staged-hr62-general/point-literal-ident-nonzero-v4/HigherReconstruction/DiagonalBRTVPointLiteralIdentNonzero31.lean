import HigherReconstruction.DiagonalBRTVQuotientModel
import HigherReconstruction.DiagonalTargetPoint
import HigherReconstruction.DiagonalEnrichedBoundaries

/-!
Detect the identity on the actual minimal closed-point factorization:
its vacuum diagonal constant coefficient is one, while every boundary
has vanishing coefficients at the origin. This is for the existing
literal free factorization, not for a newly chosen model.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open PointRecovery PointRecovery.Morita DiagonalRight DiagonalCurved DiagonalRect
open DiagonalMixed DiagonalExterior ExteriorFiniteBasis DiagonalOrdinary KoszulExteriorCone
open DiagonalClasses (cycles cls exacts)
open DiagonalEnriched (boundaries boundary_at)
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
set_option maxHeartbeats 850000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem point_id_not_origin31 : idMap (point hb) ∉ PointRecovery.origin (point hb) (point hb) 0 := by
  intro h
  let V := point hb
  let i : V.frame.idx := DiagonalExterior.vacuum (Fintype.card I)
  let ij : DiagonalRect.Slot V.frame.w V.frame.w 0 :=
    ⟨(i,i), by simp [DiagonalRect.numerator]⟩
  have hdeg : DiagonalRect.numerator V.frame.w V.frame.w 0 ij.val / 2 = 0 := by
    simp [ij, DiagonalRect.numerator]
  have hcoeff := (mem_cut ((homBasis V.frame V.frame).basis 0) Finset.univ 0 (idMap V)).mp h ij
  change ((homBasis V.frame V.frame).basis 0).repr (idMap V) ij ∈ _ at hcoeff
  rw [hom_repr, DiagonalResidue.zero_box] at hcoeff
  change constantCoeff ((V.frame.b.repr (V.frame.b i)) i
    (DiagonalRect.numerator V.frame.w V.frame.w 0 ij.val / 2)) = 0 at hcoeff
  have hunit : (1 : CompletedDiagonalSpecialization.Target k I) 0 = (1 : P k I) := by
    change Finsupp.single (0:ℤ) (1:P k I) 0 = 1
    exact Finsupp.single_eq_same
  rw [hdeg, Module.Basis.repr_self, Finsupp.single_eq_same, hunit, map_one] at hcoeff
  exact one_ne_zero hcoeff

theorem point_literal_ident_ne_zero31 (hmin : ∀ i, constantCoeff (b i) = 0) :
    (free F).dg.ident (point hb) ≠ 0 := by
  intro hzero
  let Q := point hb
  let C := (free F).dg.hom Q Q
  let z : cycles C 0 := ⟨(free F).dg.id Q,(free F).dg.closed Q⟩
  have hz : cls C 0 z = 0 := hzero
  have hx : z ∈ exacts C 0 := (Submodule.Quotient.mk_eq_zero (exacts C 0)).mp hz
  let z0 : C.X ((-1:ℤ)+1) := z.val
  have h0 : z.val ∈ boundaries C 0 := hx
  have hy : z0 ∈ boundaries C ((-1:ℤ)+1) := h0
  obtain ⟨f,hf⟩ := (boundary_at (D:=C) (n:=(-1:ℤ)) z0).mp hy
  have hQ := point_minimal hb hmin
  have hd : (Maps Q Q).d (-1) f ∈ PointRecovery.origin Q Q ((-1:ℤ)+1) := minimal_d hQ hQ f
  have hdf : (Maps Q Q).d (-1) f = idMap Q := hf
  exact point_id_not_origin31 hb (hdf ▸ hd)

#print axioms point_id_not_origin31
#print axioms point_literal_ident_ne_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
