import HigherReconstruction.PeifferCountNatural
import HigherReconstruction.FormalJetBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Literal ordinary Koszul End scalar map, with the chosen corrected
cohomology coordinates, not an asserted full ordinary tensor equality. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open scoped TensorProduct
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {I : Type w} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 5000

variable (b : I → P k I)
local notation "φ" => algebraMap k K
local notation "bK" => columns φ b

def changeOrdinary (n : ℤ) (x : (HExt.model b false).c.X n) :
    (HExt.model bK false).c.X n := ⟨endom φ I x.val,(wt_iff φ n _).mpr x.property⟩

theorem changeOrdinary_d (n : ℤ) (x : (HExt.model b false).c.X n) :
    changeOrdinary b (n+1) ((HExt.model b false).c.d n x) =
      (HExt.model bK false).c.d n (changeOrdinary b n x) :=
  Subtype.ext (on_delta φ b x.val)

theorem changeOrdinary_mul {p q n : ℤ} (h : p+q=n)
    (x : (HExt.model b false).c.X p) (y : (HExt.model b false).c.X q) :
    changeOrdinary b n ((HExt.model b false).m h x y) =
      (HExt.model bK false).m h (changeOrdinary b p x) (changeOrdinary b q y) :=
  Subtype.ext (map_mul (endom φ I) x.val y.val)

def changeCycle (n : ℤ) (x : cycles (HExt.model b false).c n) :
    cycles (HExt.model bK false).c n :=
  ⟨changeOrdinary b n x.val,by
    change (HExt.model bK false).c.d n (changeOrdinary (K:=K) b n x.val) = 0
    have h : (HExt.model b false).c.d n x.val = 0 := x.property
    rw [← changeOrdinary_d, h]
    exact Subtype.ext (map_zero (endom φ I))⟩

variable {b} (zero : ∀ i, constantCoeff (b i) = 0)

omit [Fintype I] [DecidableEq I] in
theorem map_const_zero (hz : ∀ i, constantCoeff (b i) = 0) (i : I) : constantCoeff (bK i) = 0 := by
  rw [columns,constantCoeff_map,hz i,map_zero]

theorem coords_change_cls (n : ℤ) (x : cycles (HExt.model b false).c n)
    (i : Coord I false n) :
    coords (map_const_zero (K:=K) zero) false n
      (cls (HExt.model bK false).c n (changeCycle b n x)) i =
    φ (coords zero false n (cls (HExt.model b false).c n x) i) := by
  change Side.sample Side.first (endom φ I x.val.val) i.i i.q = _
  exact on_sample φ x.val.val _ _

def cbasis (n : ℤ) : Module.Basis (Coord I false n) k (H (HExt.model b false).c n) :=
  (Pi.basisFun k (Coord I false n)).map (coords zero false n).symm

def cohomExt (n : ℤ) :
    (K ⊗[k] H (HExt.model b false).c n) ≃ₗ[K] H (HExt.model bK false).c n :=
  ((cbasis zero n).baseChange K).repr.trans (cbasis (map_const_zero (K:=K) zero) n).repr.symm

theorem cbasis_repr (n : ℤ) (x : H (HExt.model b false).c n) (i : Coord I false n) :
    (cbasis zero n).repr x i = coords zero false n x i := by
  change (Pi.basisFun k (Coord I false n)).repr (coords zero false n x) i = _
  exact Pi.basisFun_repr _ _ _ _

theorem cohomExt_cls (n : ℤ) (x : cycles (HExt.model b false).c n) (a : K) :
    cohomExt zero n (a ⊗ₜ[k] cls (HExt.model b false).c n x) =
      a • cls (HExt.model bK false).c n (changeCycle b n x) := by
  apply (cbasis (map_const_zero (K:=K) zero) n).repr.injective
  ext i
  rw [cohomExt,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    Module.Basis.baseChange_repr_tmul,cbasis_repr,map_smul,Finsupp.smul_apply,cbasis_repr,
    coords_change_cls (K:=K) zero n x i]
  simp [Algebra.smul_def,mul_comm]

#print axioms changeOrdinary_d
#print axioms changeOrdinary_mul
#print axioms coords_change_cls
#print axioms cohomExt_cls
end HigherReconstruction.ContactDescent.Small
