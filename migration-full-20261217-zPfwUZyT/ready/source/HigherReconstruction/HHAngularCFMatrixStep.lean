import HigherReconstruction.HHAngularCFMatrixSource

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


variable (o : Weight.Labels I) (P : Palette k I) (G : Graph b m)
variable (e : Slot b m) (r : Option I)

/-- Internal lemma type: literal coordinate derivatives preserve
the residual dual monomial and operate on its whole coefficient. -/
def Realizes : Prop :=
  ∀ (r : Option I) (a : Option I → ℕ) (v : Exterior k I),
    Grid.CFSource.coord o r (Relabel.slot o a v) =
      Relabel.slot o a (((flag r).hit k).act P v)

variable {o P}
variable (a : Axis b I → ℕ) (x : Inputs (Vertex b m) k I) (d₀ : Vertex b m → ℤ)

theorem coord_tensor (h : Realizes o P) :
    operate (fun u => if u = G.dst e then Grid.CFSource.coord o r else LinearMap.id)
      (encoded o a x) =
      encoded o a (applyCoord P G (constant r) x e) := by
  rw [encoded,encoded,operate_word]
  congr 1
  funext v
  by_cases y : v = G.dst e
  · subst v
    rw [if_pos rfl,payload,payload,applyCoord,if_pos rfl,h]; rfl
  rw [if_neg y,LinearMap.id_apply,payload,payload,applyCoord,if_neg (Ne.symm y)]

theorem charge_tensor (h : Realizes o P) :
    liftAt (total a d₀) (G.dst e) (axisDegree r) (Grid.CFSource.coord o r)
      (encoded o a x) =
      Weight.χ k (-axisDegree r * prefixDegree a d₀ (G.dst e)) •
        encoded o a (applyCoord P G (constant r) x e) := by
  rw [liftAt,LinearMap.smul_apply,coord_tensor G e r a x h]
  rfl

theorem subtract_total :
    bump (total a d₀) (G.dst e) (axisDegree r) =
      total a (subtract G (constant r) d₀ e) := by
  funext u
  simp only [bump,total,subtract,charge,constant]
  ring

variable {a x d₀}

theorem tensor_step (h : Realizes o P) (ha : Small a) (hx : Rated d₀ x) :
    tauOne o G (total a d₀) e r (encoded o a x) =
      (a (G.src e,r):k) • Weight.χ k (crossing G (constant r) a d₀ e) •
        encoded o (remaining a (G.src e,r)) (applyCoord P G (constant r) x e) := by
  rw [tauOne,LinearMap.smul_apply,LinearMap.comp_apply,charge_tensor G e r a x d₀ h,
    map_smul,subtract_total,dual_tensor o (G.src e) r ha (Rated.step P G r e hx)]
  simp only [← mul_smul,crossing,Configuration.dual,constant]
  let vv := subtract G (constant r) d₀ e
  rw [show axisDegree r - axisDegree r * prefixDegree a d₀ (G.dst e) -
      (1-axisDegree r)*(prefixDegree a (subtract G (constant r) d₀ e) (.inl (G.src e)) +
        subtract G (constant r) d₀ e (.inl (G.src e))) =
    axisDegree r + (-axisDegree r) * prefixDegree a d₀ (G.dst e) +
      (-(1-axisDegree r)) * (prefixDegree a vv (.inl (G.src e)) + vv (.inl (G.src e))) by
        dsimp [vv]; ring]
  rw [Weight.sign_sum,Weight.sign_sum,← mul_assoc]
  congr 1
  dsimp [vv]
  ring

#print axioms coord_tensor
#print axioms charge_tensor
#print axioms subtract_total
#print axioms tensor_step
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
