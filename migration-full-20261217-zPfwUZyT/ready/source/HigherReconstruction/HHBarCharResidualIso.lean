import HigherReconstruction.HHBarCharResidualSource
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Residual
open Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open ExteriorCoordinates

variable {g : I → Option I}

variable {y w : J → I} {o : Option I}
variable [Fintype J] {B : Blocks T b y w}
local notation "j₀" => (fun _ : J => false)

open Characteristic.Corner
namespace Layout
variable (L : Layout B o)

def forgetPairs (n : ℤ) : L.source.c.X n →ₗ[k] L.polarized.algebra.c.X n where
  toFun x := ⟨x.val,x.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pack (n : ℤ) : L.source.c.X n →ₗ[k] L.projector.algebra.c.X n :=
  (L.projector.project.app n).comp (L.forgetPairs n)

theorem ext_pack {x z : L.projector.algebra.c.X n} (e : x.val.val=z.val.val) : x=z :=
  Subtype.ext (Subtype.ext e)

theorem pack_value (z : L.source.c.X n) :
    (L.pack n z).val.val = B.project j₀ * z.val := by
  classical
  have e : B.project j₀ * z.val = z.val * B.project j₀ :=
    central B Finset.univ z.property.2
  change B.project j₀ * (z.val * B.project j₀) = _
  rw [← e,← mul_assoc,B.idem]

theorem bijective (n : ℤ) : Function.Bijective (L.pack n) := by
  classical
  constructor
  · intro x z e
    have h := congrArg (fun v : L.projector.algebra.c.X n => v.val.val) e
    dsimp only at h
    rw [L.pack_value,L.pack_value] at h
    exact Subtype.ext (distinguish B Finset.univ x.property.2 z.property.2 h)
  · intro z
    have l : B.project j₀ * z.val.val = z.val.val := congrArg Subtype.val z.property.1
    have r : z.val.val * B.project j₀ = z.val.val := congrArg Subtype.val z.property.2
    obtain ⟨x,h,f,e⟩ := L.onto z.val.property l r
    refine ⟨⟨x,h,f⟩,L.ext_pack ?_⟩
    rw [L.pack_value]
    exact e

theorem packed_d (n : ℤ) (x : L.source.c.X n) :
    L.projector.algebra.c.d n (L.pack n x) = L.pack (n+1) (L.source.c.d n x) :=
  L.projector.project.comm n (L.forgetPairs n x)

theorem packed_mul (e : p+q=n) (x : L.source.c.X p) (z : L.source.c.X q) :
    L.pack n (L.source.m e x z) = L.projector.algebra.m e (L.pack p x) (L.pack q z) := by
  apply L.ext_pack
  change (L.pack n (L.source.m e x z)).val.val = (L.pack p x).val.val * (L.pack q z).val.val
  classical
  have c : B.project j₀ * x.val = x.val * B.project j₀ :=
    central B Finset.univ x.property.2
  rw [L.pack_value,L.pack_value,L.pack_value,←mul_assoc, mul_assoc _ x.val,← c,
    ← mul_assoc,B.idem,mul_assoc]
  rfl

def innerIso : Iso L.source L.projector.algebra where
  eq n := LinearEquiv.ofBijective (L.pack n) (L.bijective n)
  d := L.packed_d
  one := by
    apply L.ext_pack
    exact (L.pack_value L.source.u).trans (mul_one _)
  mul := L.packed_mul

#print axioms innerIso
#print axioms packed_d
end Layout


end Residual
end Axis
end HigherReconstruction.Characteristic.K
