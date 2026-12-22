import HigherReconstruction.DiagonalBRTVCWBoundedSingularStalkReads
import HigherReconstruction.DiagonalBRTVCWBoundedSingularStageComplex

/-! Read the two actual differentials through the exact retained stalk
rows of every Ω-stage. The positive-stage target differential is
literally zero for a single-degree stalk. This constructs the two
necessary chain squares, not a global functor into a brutal window. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStalkDifferential
open StalkBounded (object)
open BoundedSingularStage (Carrier)
open BoundedSingularStalkRead (rowRead rowRead_exterior)
open BoundedSingularStalkReads (readMinus readZero readPlus)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularInternal (internalStage postD)
open BoundedSingularExterior (exteriorStage)
open BoundedOmegaDifferential (omegaD)
open BoundedSourceTensor (sourceD)
open GenericDiagram (incoming outgoing)
open GenericTensorDescend (coface)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

private theorem source_stalk_zero (M : Coh R) (p : ℕ) (i : ℤ) :
    sourceD k (object M) p i = 0 := by
  have hz : (object M).cochain.d i = 0 := rfl
  rw [sourceD, hz, map_zero]

theorem stage_internal_zero (q : ℤ) (t : ℕ) (a : Carrier k (object M) (object N) t q) :
    internalStage k (A:=object M) (B:=object N) q t a = 0 := by
  funext p i
  have hp : postD k (object N) q p t i = 0 := by
    simp only [postD, omegaD, source_stalk_zero, smul_zero, LinearMap.comp_zero]
  simp only [internalStage, hp, source_stalk_zero, LinearMap.zero_comp, LinearMap.comp_zero,
    smul_zero, sub_zero, Pi.zero_apply]

theorem stalk_d_exterior (q : ℤ) (t : ℕ) (a : Carrier k (object M) (object N) t q) :
    (stageComplex k (object M) (object N) t).d q a =
      exteriorStage k (A:=object M) (B:=object N) q t a := by
  change internalStage k (A:=object M) (B:=object N) q t a +
    exteriorStage k (A:=object M) (B:=object N) q t a = _
  rw [stage_internal_zero]
  exact zero_add _

theorem read_incoming (t : ℕ) :
    (readZero k M N t).comp ((stageComplex k (object M) (object N) t).d (-1)) =
      (incoming k M N t).comp (readMinus k M N t) := by
  apply LinearMap.ext
  intro a
  cases t with
  | zero =>
    have ha : a = 0 :=
      FirstThetaStalkSupport.negative_zero k (M:=M) (N:=N) (by omega : (-1 : ℤ) < 0) a
    simp only [ha, LinearMap.comp_apply, map_zero]
  | succ t =>
    simp only [LinearMap.comp_apply, stalk_d_exterior]
    change rowRead k (M:=M) (N:=N) 0 (t+1) (t+1) _
        (exteriorStage k (A:=object M) (B:=object N) (-1) (t+1) a) =
      -(coface k R M t (t+1) (rowRead k (M:=M) (N:=N) (-1) t (t+1) _ a))
    exact (rowRead_exterior k (M:=M) (N:=N) (-1) t (t+1) (by omega) (by omega) a).trans
      (neg_one_smul k _)

theorem read_outgoing (t : ℕ) :
    (readPlus k M N t).comp ((stageComplex k (object M) (object N) t).d 0) =
      (outgoing k M N t).comp (readZero k M N t) := by
  apply LinearMap.ext
  intro a
  simp only [LinearMap.comp_apply, stalk_d_exterior]
  change rowRead k (M:=M) (N:=N) 1 (t+1) t _
      (exteriorStage k (A:=object M) (B:=object N) 0 t a) =
    coface k R M t t (rowRead k (M:=M) (N:=N) 0 t t _ a)
  exact (rowRead_exterior k (M:=M) (N:=N) 0 t t (by omega) (by omega) a).trans (one_smul k _)

#print axioms stage_internal_zero
#print axioms read_incoming
#print axioms read_outgoing
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStalkDifferential
end
