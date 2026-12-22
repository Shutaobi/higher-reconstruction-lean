import HigherReconstruction.DiagonalBRTVCWBoundedSingularStalkLimits
import HigherReconstruction.DiagonalBRTVCWBoundedSingularStalkDifferential
import HigherReconstruction.DiagonalBRTVCWSelectedFullFirstY
import HigherReconstruction.DiagonalBRTVCWDegreeZeroBoundary

/-! Actual H⁰ readback of the full singular Yoneda Hom on the original
stalks to the trusted finite-degree limit calculation. Only the two
degrees adjacent to H⁰ are used for this quotient map; the full
singular Hom is not replaced by the window. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStalkHZero
open DiagonalTower (Chain)
open DiagonalClasses (H cycles cls exacts onH)
open DiagonalEnriched (boundaries)
open StalkBounded (object)
open BoundedSingularStalkLimits (minus zero plus minus_j zero_j plus_j)
open BoundedSingularStalkDifferential (read_incoming read_outgoing)
open BoundedSingularStalkReads (readMinus readZero readPlus)
open BoundedSingularStalkRead (rowRead_theta_first)
open BoundedSingularHom (Limit j differential differential_j firstIota firstIota_thetaClass)
open GenericLimit (dIn dOut dIn_apply_of dOut_apply_of jZero)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

private abbrev full (M N : Coh R) := BoundedSingularHom.cochain k (object M) (object N)
private abbrev old (M N : Coh R) := GenericLimitHZero.cochainWindow k M N

private def actualIncoming (M N : Coh R) :
    Limit k (object M) (object N) (-1) →ₗ[k] Limit k (object M) (object N) 0 :=
  differential k (object M) (object N) (-1)

theorem incoming_square (M N : Coh R) :
    (zero k M N).comp (actualIncoming k M N) = (dIn k M N).comp (minus k M N) := by
  apply Module.DirectLimit.hom_ext
  intro t
  apply LinearMap.ext
  intro a
  change zero k M N (actualIncoming k M N (j k (object M) (object N) (-1) t a)) =
    dIn k M N (minus k M N (j k (object M) (object N) (-1) t a))
  have hd : actualIncoming k M N (j k (object M) (object N) (-1) t a) =
      j k (object M) (object N) 0 t
        ((BoundedSingularStageComplex.stageComplex k (object M) (object N) t).d (-1) a) :=
    differential_j k (object M) (object N) (-1) t a
  have hs : readZero k M N t ((BoundedSingularStageComplex.stageComplex k (object M) (object N) t).d (-1) a) =
      GenericDiagram.incoming k M N t (readMinus k M N t a) :=
    LinearMap.congr_fun (read_incoming k (M:=M) (N:=N) t) a
  rw [hd, zero_j, minus_j, dIn_apply_of, hs]

theorem outgoing_square (M N : Coh R) :
    (plus k M N).comp (differential k (object M) (object N) 0) =
      (dOut k M N).comp (zero k M N) := by
  apply Module.DirectLimit.hom_ext
  intro t
  apply LinearMap.ext
  intro a
  change plus k M N (differential k (object M) (object N) 0 (j k (object M) (object N) 0 t a)) =
    dOut k M N (zero k M N (j k (object M) (object N) 0 t a))
  have hs : readPlus k M N t ((BoundedSingularStageComplex.stageComplex k (object M) (object N) t).d 0 a) =
      GenericDiagram.outgoing k M N t (readZero k M N t a) :=
    LinearMap.congr_fun (read_outgoing k (M:=M) (N:=N) t) a
  rw [differential_j, plus_j, zero_j, dOut_apply_of, hs]

private def readCycles (M N : Coh R) : cycles (full k M N) 0 →ₗ[k] cycles (old k M N) 0 where
  toFun a := ⟨zero k M N a.val, LinearMap.mem_ker.mpr (by
    have h : (full k M N).d 0 a.val = 0 := LinearMap.mem_ker.mp a.property
    calc
      _ = plus k M N ((full k M N).d 0 a.val) := (LinearMap.congr_fun (outgoing_square k M N) a.val).symm
      _ = _ := (congrArg (plus k M N) h).trans (map_zero (plus k M N)))⟩
  map_add' a b := Subtype.ext ((zero k M N).map_add a.val b.val)
  map_smul' c a := Subtype.ext ((zero k M N).map_smul c a.val)

private theorem preservesBoundary (M N : Coh R) (a : (full k M N).X 0)
    (h : a ∈ boundaries (full k M N) 0) : zero k M N a ∈ boundaries (old k M N) 0 := by
  obtain ⟨x,hx⟩ := (CWDegreeZeroBoundary.boundary_at_zero (full k M N) a).1 h
  have hx' : actualIncoming k M N x = a := eq_of_heq hx
  have hc : zero k M N (actualIncoming k M N x) = dIn k M N (minus k M N x) :=
    LinearMap.congr_fun (incoming_square k M N) x
  refine (CWDegreeZeroBoundary.boundary_at_zero (old k M N) (zero k M N a)).2 ⟨minus k M N x, ?_⟩
  exact heq_of_eq (hc.symm.trans (congrArg (zero k M N) hx'))

def readHZero (M N : Coh R) : H (full k M N) 0 →ₗ[k] H (old k M N) 0 :=
  (exacts (full k M N) 0).mapQ (exacts (old k M N) 0) (readCycles k M N)
    (fun x hx => preservesBoundary k M N x.val hx)

theorem readHZero_theta {M N : Coh R} (f : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    readHZero k M N (onH (firstIota k (object M) (object N)) 0
        (BoundedFirstY.thetaClass k (A:=object M) (B:=object N) f)) =
      StalkComplex.thetaClass k f := by
  rw [firstIota_thetaClass]
  change cls (old k M N) 0 (readCycles k M N
      (BoundedSingularHom.thetaCycle k (A:=object M) (B:=object N) f)) = _
  unfold StalkComplex.thetaClass GenericLimitHZero.classOf classAfterStageZero
  apply congrArg (cls (old k M N) 0)
  apply Subtype.ext
  exact (zero_j k M N 0 (BoundedTheta.thetaChain k (A:=object M) (B:=object N) f)).trans
    (congrArg (jZero k M N 0) (rowRead_theta_first k f))

variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "C₀" => s.cokernel (point hb)
local notation "K₀" => Coh.residue R

theorem selected_full_singular_read :
    readHZero k C₀ K₀ (onH (firstIota k (object C₀) (object K₀)) 0
      (BoundedFirstY.thetaClass k (A:=object C₀) (B:=object K₀)
        (SelectedFirstLocalization.selectedArrow s h hb))) =
      cls (old k C₀ K₀) 0 (FoldPV.foldedCycle s h hb) :=
  (readHZero_theta k (M:=C₀) (N:=K₀) (SelectedFirstLocalization.selectedArrow s h hb)).trans
    ((StalkComplex.selected_chain_class k s h hb).trans (FoldPV.folded_theta_hzero s h hb).symm)

#print axioms incoming_square
#print axioms outgoing_square
#print axioms readHZero
#print axioms readHZero_theta
#print axioms selected_full_singular_read
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStalkHZero
end
