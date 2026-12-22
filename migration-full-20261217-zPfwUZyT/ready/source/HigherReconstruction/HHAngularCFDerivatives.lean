import HigherReconstruction.HHAngularCFOrderSum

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

namespace OrderingSign
variable (G : Graph b m) (c : Colour b m I) (d : Vertex b m → ℤ)
    (e f : Slot b m) (v : Vertex b m)

variable (P : Palette k I)

theorem euler_constant (w : List I) :
    euler P (Unary.wedge k w) = 0 := by
  have h := P.span ⟨w,rfl⟩
  refine Submodule.span_induction (p:=fun x _ => euler P x = 0) ?_ ?_ ?_ ?_ h
  · intro y hy
    let a : P.S := ⟨y,hy⟩
    have eq : P.basic (a,0) = y := P.basic_axis a
    rw [← eq,euler_basis,Int.cast_zero,zero_smul]
  · exact map_zero _
  · intro x y _ _ e f; rw [map_add,e,f,add_zero]
  · intro c x _ e;rw [map_smul,e,smul_zero]

theorem euler_contracted (i : I) (w : List I) :
    euler P (D k i (Unary.wedge k w)) = 0 := by
  induction w with
  | nil => rw [show Unary.wedge k ([]:List I) = 1 from rfl,D_one,map_zero]
  | cons j w ih =>
    have a := euler_constant P [j]
    rw [wedge_cons,show Unary.wedge k ([]:List I) = 1 from rfl,mul_one] at a
    rw [wedge_cons,D_cons,map_sub,euler_mul,a,ih,zero_mul,mul_zero,zero_add,sub_zero]
    split
    · exact euler_constant P w
    exact map_zero _

theorem euler_D (i : I) (x : Exterior k I) :
    euler P (D k i x) = D k i (euler P x) := by
  have h : (euler P).comp (D k i) = (D k i).comp (euler P) := by
    apply P.basic.ext
    intro p
    rw [LinearMap.comp_apply,LinearMap.comp_apply,euler_basis,map_smul,P.basic_eq]
    change euler P (Monomial.Graph.diff k i (period k p.2 • p.1.val)) =
      (p.2:k) • Monomial.Graph.diff k i (period k p.2 • p.1.val)
    rw [map_smul,← P.word_eq p.1,euler_period,
      show euler P (Monomial.Graph.diff k i (Unary.wedge k (P.repr p.1))) = 0 from
        euler_contracted P i _,smul_zero,zero_add]
  exact DFunLike.congr_fun h x

theorem derivative_D (i : I) (x : Exterior k I) :
    du P (D k i x) = D k i (du P x) := by
  rw [du_apply,euler_D,du_apply]
  exact (map_smul (Monomial.Graph.diff k i) (period k (-1)) (euler P x)).symm

theorem exterior_cross (i j : I) (x : Exterior k I) :
    D k i (D k j x) = -D k j (D k i x) :=
  CliffordAlgebra.contractLeft_comm (Q:=0) (R:=Periodic k) (M:=I → Periodic k)
    (LinearMap.proj i) (LinearMap.proj j) x

def stepAt (a : Option I) : Module.End k (Exterior k I) := ((flag a).hit k).act P

theorem swap_step (a b : Option I) (x : Exterior k I) :
    stepAt P b (stepAt P a x) =
      Weight.χ k (axisDegree a*axisDegree b) • stepAt P a (stepAt P b x) := by
  cases a <;> cases b <;>
    simp [stepAt,flag,Label.hit,Hit.act,Weight.χ,axisDegree]
  · exact (derivative_D P _ _).symm
  · exact derivative_D P _ _
  exact exterior_cross _ _ _

#print axioms euler_constant
#print axioms euler_contracted
#print axioms euler_D
#print axioms derivative_D
#print axioms exterior_cross
#print axioms swap_step
end OrderingSign
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
