import HigherReconstruction.HHAngularCFReference
/-! Count occurs for one graph vertex of arbitrary valence, preserving
the ordered derivative labels even when letters are repeated. -/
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
namespace Cubic
variable {G : Graph b m} {c : Colour b m I} {j : Fin (b+1) → Key I}

open HigherReconstruction.ContactFormal.BarAdjacent
open Star.Occurrence
namespace Flags
variable {V : Type*} [AddCommMonoid V]


def paint (a : Graph.Star.Label I n) := Smith.representative a.1 ∘ a.2

def mon (w : Fin n → I) : ↥(Smith.layer I n) :=
  ⟨Smith.ind w,Smith.in_layer.mpr (Smith.ind_degree w)⟩

theorem count (w : Fin n → I) (i : I) : countColor w i = Smith.ind w i := by
  rw [Smith.ind,Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply,← Finset.sum_filter,sum_const,smul_eq_mul,mul_one]
  rfl

theorem paint_mon (a : Graph.Star.Label I n) : mon (paint a) = a.1 := by
  apply Subtype.ext
  change Smith.ind (Smith.representative a.1 ∘ a.2) = _
  rw [← Smith.represents a.1]
  ext i
  rw [← count,← count,countColor_rename]

theorem exists_perm (w : Fin n → I) :
    Nonempty (Lab (Smith.representative (mon w)) w) := by
  let v := Smith.representative (mon w)
  have r (i : I) : countColor w i = countColor v i := by
    rw [count,count,Smith.represents]
    rfl
  let e : ∀ i,Fiber w i ≃ Fiber v i := fun i =>
    Fintype.equivOfCardEq (by rw [← countColor_fiber,← countColor_fiber,r])
  exact ⟨Equiv.ofFiberEquiv e,funext fun i => Equiv.ofFiberEquiv_map e i⟩

def localFiber (w : Fin n → I) :
    {a : Graph.Star.Label I n // paint a = w} ≃ Lab (Smith.representative (mon w)) w where
  toFun a := ⟨a.val.2,by
    have e : mon w = a.val.1 := (congrArg mon a.property.symm).trans (paint_mon a.val)
    rw [e];exact a.property⟩
  invFun π := ⟨(mon w,π.val),π.property⟩
  left_inv a := by
    apply Subtype.ext
    exact Prod.ext ((congrArg mon a.property.symm).trans (paint_mon a.val)) rfl
  right_inv _ := rfl

def copies (w : Fin n → I) : ℕ := ∏ i,(Smith.ind w i).factorial

theorem count_fibre (w : Fin n → I) :
    (univ.filter (fun a : Graph.Star.Label I n => paint a = w)).card = copies w := by
  obtain ⟨π⟩ := exists_perm w
  rw [← Fintype.card_subtype,Fintype.card_congr (localFiber w),cardinal _ _ π,copies]
  simp only [count]

theorem ordered_local (F : (Fin n → I) → V) :
    ∑ a : Graph.Star.Label I n, F (paint a) = ∑ w,copies w • F w := by
  rw [← Finset.sum_fiberwise' univ paint F]
  apply sum_congr rfl
  intro w _
  rw [sum_const,count_fibre]

#print axioms count
#print axioms paint_mon
#print axioms exists_perm
#print axioms localFiber
#print axioms count_fibre
#print axioms ordered_local
end Flags
end Cubic
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
