import HigherReconstruction.HHAngularCFIntrinsicScalar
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


/-- The arity-zero product contributes to both ends of the coproduct;
on the empty invariant input only its own self-bracket survives. -/
theorem multiplication_square (P : Palette k I) :
    Unsuspend.Q₂ (Unsuspend.susp P) 1 1 (Unsuspend.μ P) (Unsuspend.μ P) = 0 := by
  have g : ArrayGraded (Unsuspend.susp P) 1 (Taylor.mu₀ P) := by
    rw [← Taylor.dg₀_m]; exact (Taylor.dg₀ P).grade
  have e : Taylor.bracket (Unsuspend.susp P) 1 1 (Taylor.mu₀ P) (Taylor.mu₀ P) = 0 := by
    rw [← Taylor.dg₀_m]; exact Taylor.base_square (Taylor.dg₀ P)
  have q := Unsuspend.move_bracket g g
  rw [e,smul_zero,map_zero,Unsuspend.multiplication] at q
  exact neg_eq_zero.mp q.symm

theorem empty_post (R : Grid.Table P) (e : R [] = Unsuspend.μ P) (j : Fin 0 → Key I) :
    Unsuspend.post R j = 0 := by
  have sz : Grid.index ([] : List (Key I)) = 1 := by simp [Grid.index]
  simp only [Unsuspend.post, Grid.Sym.orderedFaces, List.ofFn_zero,
    List.take_nil,List.drop_nil,e,sz,multiplication_square,smul_zero,sum_const_zero]

theorem empty_target (R : Grid.Table P) (e : Grid.Sym.average R [] = Unsuspend.μ P)
    (z : Inv k I 0) : targetRead R 0 z = 0 := by
  change targetRead R 0 z = (0 : Inv k I 0 →ₗ[k] Arrays P) z
  refine (on_tensors (fun _ => True) (targetRead R 0) 0).mp ?_ z (fun _ _ _ => trivial)
  intro j _
  rw [on_outputs,empty_post _ e,LinearMap.zero_apply]

def Every (R : Grid.Table P) (o : Weight.Labels I) : Prop :=
  ∀ {n : ℕ}, ∀ z : Inv k I n, Supported (fun j => 0 ≤ j.r) z →
    ∀ w : List (E P), (∀ x ∈ w,0 ≤ x.2) →
      Norm.Q₂ (target P) (symmetry P) (pairMap R n z) w = afterLower R o n z w

theorem every_iff (R : Grid.Table P) (o : Weight.Labels I)
    (e : Grid.Sym.average R [] = Unsuspend.μ P) : Every R o ↔ Equation7 R o := by
  constructor
  · exact fun h _ _ z => h z
  intro h n z hz w hw
  by_cases hn : 0 < n
  · exact h hn z hz w hw
  obtain rfl : n = 0 := by omega
  change targetRead R 0 z w = afterLower R o 0 z w
  rw [empty_target _ e,afterLower,dif_neg (by decide),LinearMap.zero_apply]

theorem all_orders [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {L : SlotOrders} (h : Orders L) :
    Every (measured A o P L) o ↔ A5 A o P := by
  have e : Grid.Sym.average (measured A o P L) [] = Unsuspend.μ P := by
    rw [mean,matrixComponent_eq A o P h,Unsuspend.zero_component]
  exact (every_iff _ o e).trans (selected A o P h)

#print axioms multiplication_square
#print axioms empty_post
#print axioms empty_target
#print axioms every_iff
#print axioms all_orders
end Intrinsic
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
