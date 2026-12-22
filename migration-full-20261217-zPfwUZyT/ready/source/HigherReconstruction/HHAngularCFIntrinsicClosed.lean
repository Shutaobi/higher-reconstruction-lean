import HigherReconstruction.HHAngularCFIntrinsicSeven
import HigherReconstruction.OddRoofSquareLink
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


open Grid.Sym.Power.Slice.Bar Grid.Sym.Power.Slice.Bar.Square

theorem polynomial (o : Weight.Labels I) (z : Inv k I (2+b))
    (hs : Supported (fun j => 0 ≤ j.r) z) :
    Supported (fun j => 0 ≤ j.r) (lowering k o b z) := by
  rw [lower_neg k o b (W:=2) (by decide),LinearMap.smul_apply]
  exact Submodule.smul_mem (domain k (fun j => 0 ≤ j.r) (1+b)) _
    (insert_polynomial (W:=2) (by decide) o z hs)

theorem read_source (R : Grid.Table P) (o : Weight.Labels I)
    (z : Inv k I (2+b)) :
    afterLower R o (2+b) z =
      ((1+b).factorial:k)⁻¹ • rowMap R (1+b) (lowering k o b z).val := by
  have e : ∀ n, ∀ h : n = 2+b, afterLower R o n = afterLowerAt R o n b h := by
    intro n h
    rw [afterLower,dif_pos (show 2 ≤ n by omega)]
    have hb : n - 2 = b := by omega
    subst b
    rfl
  rw [e _ rfl,← evaluate_fixed]
  rfl

theorem crossing (o : Weight.Labels I) (z : Inv k I (2+b))
    (hw : 1 < W) :
    embed k (Key I) (1+b) (lowering k o b z).val =
       (-1:k) • D hw k o (embed k (Key I) (2+b) z.val) := by
  rw [lower_neg _ _ _ hw,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
    map_smul,Grid.Sym.Power.Slice.Bar.invariant]

theorem twice (o : Weight.Labels I) (z : Inv k I (2+b))
    (j : ℕ) (e : 1+b = 2+j) :
    let z' : Inv k I (2+j) := e ▸ lowering k o b z
    lowering k o j z' = 0 := by
  have t : ∀ s n : ℕ, ∀ h : s = n, ∀ x : Inv k I s,
      embed k (Key I) n ((h ▸ x : Inv k I n).val) =
      embed k (Key I) s x.val := by
    intro s n h x
    subst n
    rfl
  dsimp only
  apply Subtype.ext
  apply embed_injective k (Key I) (1+j)
  rw [crossing o _ (W:=2) (by decide),t,crossing o _ (W:=2) (by decide),map_smul,
    Grid.Sym.Power.Slice.Bar.Square.square,smul_zero,smul_zero]
  exact (map_zero _).symm

#print axioms polynomial
#print axioms read_source
#print axioms crossing
#print axioms twice
end Intrinsic
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
