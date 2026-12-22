import HigherReconstruction.HHAngularCFMatrixPayload
import HigherReconstruction.OddRoofCFRelease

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
open Grid.CFSource


variable (o : Weight.Labels I) (i : Fin (b+1)) (r : Option I)
variable {a : Axis b I → ℕ} {x : Inputs (Vertex b m) k I} {d₀ : Vertex b m → ℤ}

def moveSign (r : Option I) (dv : ℤ) : k := Weight.χ k (-(1-axisDegree r)*dv)

theorem debit (ha : Small a) (hx : Rated d₀ x) :
    Grid.CFSource.dual o r (payload o a x (.inl i)) =
      ((a (i,r):k) * moveSign r (d₀ (.inl i))) • payload o (remaining a (i,r)) x (.inl i) := by
  rw [payload,payload,decrement]
  cases r with
  | some u =>
    rw [Relabel.dual_theta,show moveSign (k:=k) (some u) (d₀ (.inl i)) = 1 by
      simp only [moveSign,axisDegree,sub_self,neg_zero,zero_mul]; rfl,mul_one]
    rfl
  | none =>
    obtain ⟨d₁,hy⟩ := hx (.inl i)
    have l : supply (m:=m) a (.inl i) none ≤ 1 := ha i
    rw [Relabel.dual_u o _ l hy.int,← mul_smul]
    have e : -(1-axisDegree (none : Option I)) * d₀ (.inl i) = d₀ (.inl i) := by
      simp only [axisDegree]; ring
    rw [moveSign,e]; rfl

theorem debit_tensor (ha : Small a) (hx : Rated d₀ x) :
    operate (fun u => if u = Sum.inl i then Grid.CFSource.dual o r else LinearMap.id)
      (encoded o a x) =
      ((a (i,r):k) * moveSign r (d₀ (.inl i))) • encoded o (remaining a (i,r)) x := by
  rw [encoded,encoded,operate_word]
  apply word_slot (.inl i)
  · rw [if_pos rfl,debit o i r ha hx]
  intro u hu
  rw [if_neg hu,LinearMap.id_apply,payload,payload,untouched a i r u hu]

theorem dual_tensor (ha : Small a) (hx : Rated d₀ x) :
    liftAt (total a d₀) (.inl i) (1-axisDegree r) (Grid.CFSource.dual o r) (encoded o a x) =
      ((a (i,r):k) * Weight.χ k (-(1-axisDegree r) *
          (prefixDegree a d₀ (.inl i)+d₀ (.inl i)))) •
        encoded o (remaining a (i,r)) x := by
  rw [liftAt,LinearMap.smul_apply,debit_tensor o i r ha hx,← mul_smul,mul_add,Weight.sign_sum]
  change (Weight.χ k (-(1-axisDegree r)*prefixDegree a d₀ (.inl i)) *
      ((a (i,r):k)*Weight.χ k (-(1-axisDegree r)*d₀ (.inl i)))) • _ = _
  congr 1
  ring

#print axioms debit
#print axioms debit_tensor
#print axioms dual_tensor
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
