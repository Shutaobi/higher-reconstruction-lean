import HigherReconstruction.HHAngularCFMatrixFormula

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

namespace Polynomial
open Weight.CellLink (joint joint_total joint_total_support joint_width joint_width_support)
variable {p t q r : ℤ} {v u : Exterior k I}

variable (o : Weight.Labels I)

/-- Genuine nonnegative Laurent monomials in the base algebra, not
an adic closure. Each element of the span uses finitely many words. -/
def basePart (k : Type) [Field k] [CharZero k] (p : ℤ) : Submodule k (Exterior k I) :=
  Submodule.span k {x | ∃ a : ℤ × Finset I, 0 ≤ a.1 ∧ 2*a.1+a.2.card = p ∧
    x = joint o k a}

theorem base_mem (h : Hom v (p,t)) (e : 0 ≤ p-t) :
    v ∈ basePart o k p := by
  rw [← (joint o k).linearCombination_repr v,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  have nz := Finsupp.mem_support_iff.mp ha
  have d : 2*a.1 + a.2.card = p := joint_total_support o h.int nz
  have he : v ∈ CF.part k I t := h.ext
  rw [CF.part] at he
  split at he
  · have hw := joint_width_support o he nz
    exact Submodule.subset_span ⟨a,by omega,d,rfl⟩
  · have z : v=0 := by simpa using he
    simp [z] at nz

theorem base_hom (a : ℤ × Finset I) :
    Hom (joint o k a) (2*a.1+a.2.card,a.2.card) := by
  refine ⟨joint_total o a,?_⟩
  rw [show ((2*a.1+a.2.card,(a.2.card:ℤ)) : Pair).2 = (a.2.card:ℤ) from rfl,part_nat]
  exact joint_width o a

theorem base_one : (1 : Exterior k I) ∈ basePart o k 0 :=
  base_mem (t:=0) o Hom.unit le_rfl

variable {o}
theorem base_mul (h : v ∈ basePart o k p) (g : u ∈ basePart o k q) :
    v*u ∈ basePart o k (p+q) := by
  refine Submodule.span_induction₂
    (p:=fun x y _ _ => x*y ∈ basePart o k (p+q)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h g
  · rintro _ _ ⟨a,ha,rfl,rfl⟩ ⟨b,hb,rfl,rfl⟩
    apply base_mem o ((base_hom o a).mul (base_hom o b))
    omega
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  · intro a x y _ _ hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ a hx
  intro a x y _ _ hx
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ a hx

#print axioms base_mem
#print axioms base_hom
#print axioms base_one
#print axioms base_mul
end Polynomial
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
