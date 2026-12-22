import HigherReconstruction.HHAngularCFIntrinsic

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


/-- The output of the actual CF p.29 bilateral contraction, indexed
by Euler keys and *not* the logarithmic bracket with an implicit sign. -/
def collision (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (i j : Key I) : Key I →₀ k where
  support := Unsuspend.support (Grid.CFSource.B o k) i j
  toFun := Grid.CFSource.B o k i j
  mem_support_toFun := Unsuspend.support_iff (Unsuspend.bilateral o) i j

theorem collision_neg (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (i j : Key I) (hw : 1 < W) :
    collision k o i j = -pairKeys hw k o i j := by
  ext t
  rw [Finsupp.neg_apply,pairKeys_entry]
  exact Grid.CFSource.match_entry o k i j t

def sourcePair (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) :
    Grid.Sym.Power.Space k (Key I) 2 →ₗ[k] (Key I →₀ k) :=
  (2:k)⁻¹ • Grid.Sym.Power.extend k (fun X : Fin 2 → Key I => collision k o (X 0) (X 1))

theorem pair_neg (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) (hw : 1 < W) :
    sourcePair k o = -Grid.Sym.Power.Slice.binary hw k o := by
  apply Grid.Sym.Power.tensor_ext
  intro X
  rw [sourcePair,LinearMap.smul_apply,extend_word,LinearMap.neg_apply,Grid.Sym.Power.Slice.binary,
    LinearMap.smul_apply,extend_word,collision_neg k _ _ _ hw,smul_neg]

theorem on_pair (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (X : Fin 2 → Key I) (t : Key I) :
    sourcePair k o (polarized k X).val t = Grid.CFSource.B o k (X 0) (X 1) t := by
  rw [pair_neg k o (W:=2) (by decide),LinearMap.neg_apply,binary_word,
    Finsupp.neg_apply,pairKeys_entry,Grid.CFSource.match_entry]

/-- Deconcatenate one pair, apply the true contraction and inclusively
graft the result with its graded signed suffix. -/
def lowering (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) (b : ℕ) :
    Inv k I (2+b) →ₗ[k] Inv k I (1+b) :=
  (graft k I b).comp ((TensorProduct.map (sourcePair k o) LinearMap.id).comp
    ((Grid.Sym.Power.Slice.delta k (Key I) 2 b).comp (Inv k I (2+b)).subtype))

theorem lower_neg (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (b : ℕ) (hw : 1 < W) :
    lowering k o b = (-1:k) • insertQ hw k o b := by
  have e : TensorProduct.map (sourcePair k o)
      (LinearMap.id : Module.End k (Grid.Sym.Power.Space k (Key I) b)) =
      (-1:k) • TensorProduct.map (Grid.Sym.Power.Slice.binary hw k o) LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    rw [TensorProduct.map_tmul,LinearMap.smul_apply,TensorProduct.map_tmul,
      pair_neg _ _ hw,LinearMap.neg_apply,← neg_one_smul k,TensorProduct.smul_tmul']
  ext z : 1
  simp only [lowering,e,LinearMap.comp_apply,LinearMap.smul_apply,map_smul,insertQ,Grid.Sym.Power.Slice.splice]

#print axioms collision_neg
#print axioms pair_neg
#print axioms on_pair
#print axioms lower_neg
end Intrinsic
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
