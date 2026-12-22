import HigherReconstruction.HHAngularCFIntrinsicBracket

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration



namespace Cross
namespace Matrix
namespace Intrinsic
open Grid.Sym Grid.Sym.Power Grid.Sym.Power.Slice
open Unsuspend (susp ordinaryBrace gersten)


def targetRead (R : Grid.Table P) (n : ℕ) : Inv k I n →ₗ[k] Arrays P :=
  (Norm.Q₂ (target P) (symmetry P)).comp (pairMap R n)

theorem on_outputs (R : Grid.Table P) (j : Fin n → Key I) :
    targetRead R n (polarized k j) = Unsuspend.post (Grid.Sym.average R) j := by
  rw [targetRead,LinearMap.comp_apply,pairMap_at,Norm.rowTensor,Norm.Q₂_all,Unsuspend.post]
  let B := fun a b => Unsuspend.Q₂ (Unsuspend.susp P) (Grid.index a) (Grid.index b)
    (Grid.Sym.average R a) (Grid.Sym.average R b)
  suffices (∑ s : Finset (Fin n),Weight.χ k (inversions (shifts j) (unshuffle s)) •
      target P (Norm.level (shifts j) s) (Norm.level (shifts j) sᶜ)
        (Grid.Sym.average R (Grid.sublist j s)) (Grid.Sym.average R (Grid.sublist j sᶜ))) =
      Grid.Sym.orderedFaces j B from congrArg ((2:k)⁻¹ • ·) this
  rw [Grid.Sym.orderedFaces,← signed_sum k j B]
  apply sum_congr rfl
  intro s _
  rw [Norm.level_keys,Norm.level_keys,target_eval,unshuffle_sign]
  rfl

def sourceRead (R : Grid.Table P) (o : Weight.Labels I) (n : ℕ) :
    Inv k I n →ₗ[k] Arrays P := -Grid.Sym.Power.Slice.ordinary R o n

theorem on_inputs (R : Grid.Table P) (o : Weight.Labels I) (j : Fin n → Key I) :
    sourceRead R o n (polarized k j) =
      Unsuspend.pre (Grid.Sym.average R) (Grid.CFSource.B o k) j := by
  rw [sourceRead,LinearMap.neg_apply,← ordinary_at (W:=2) (by decide),
    ← Motion.source_eq,← Stokes.source_eq]
  simp only [Stokes.source,Unsuspend.pre,Unsuspend.support_eq (Unsuspend.bilateral o),
    Grid.CFSource.match_entry,neg_smul,sum_neg_distrib,smul_neg]

#print axioms on_outputs
#print axioms on_inputs
end Intrinsic
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
