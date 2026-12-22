import HigherReconstruction.HHAngularGraphMotion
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
open MvPolynomial

theorem random_var {B : Type} (a : B → Move J) (p : MvPolynomial B k) :
    Scalar (fun z => atZ (fun i => eval z (a i)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [atZ,eval_C];exact Scalar.fixed c
  | add p q hp hq =>
    simp only [atZ,map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [atZ,map_mul,eval_X]
    exact hp.mul (Scalar.int (a i))

theorem substitute {B : Type} {g : Var B → Exterior k I} (a : B → Move J) (h : Law g) :
    Law (fun z => g (fun i => eval z (a i))) := by
  induction h with
  | pure p x =>
    obtain ⟨q,t⟩ := random_var a p
    dsimp only at t
    simp only [t]
    exact Law.pure q x
  | plus _ _ r s => exact r.plus s

theorem bind_expr {B : Type} [Fintype B] [DecidableEq B] {f : Inputs B k I → Exterior k I}
    (h : Expr P Finset.univ f) (a : B → Move J) (v : Inputs B k I) :
    Wave P (∑ i,a i) (fun z => P.basic.repr (f (fun i => period k (eval z (a i)) • v i))) := by
  obtain ⟨g,m,r⟩ := h.shift v
  refine ⟨_,substitute a m,?_⟩
  intro z
  dsimp only at r ⊢
  rw [P.shift_basic,r (fun i => eval z (a i)),degreeSum,map_sum]

abbrev axis (x : E P) (a : Move J) (z : Var J) : E P := (x.1,x.2+eval z a)

namespace Wave
variable {a b : Move J} {f g : Var J → L P}

theorem fixed_substitution (b : Move J) (T : Var J → E P → L P)
    (h : ∀ x, Wave P (b+a) (fun z => T z (axis x a z))) (l : L P) :
    Wave P (b+a) (fun z => Finsupp.linearCombination k (T z) (Unfold.shift (eval z a) l)) := by
  induction l using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero]
    exact zero P _
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | single x c =>
    simp only [Unfold.shift_single,Finsupp.linearCombination_single]
    exact (h x).mul c

theorem substitution (u : Wave P a f) (b : Move J) (T : Var J → E P → L P)
    (h : ∀ x, Wave P (b+a) (fun z => T z (axis x a z))) :
    Wave P (b+a) (fun z => Finsupp.linearCombination k (T z) (f z)) := by
  obtain ⟨w,hp,e⟩ := u
  simp only [e]
  clear e
  induction hp with
  | pure p x =>
    simp only [map_smul]
    exact (fixed_substitution b T h (P.basic.repr x)).scale ⟨p,fun _ => rfl⟩
  | plus _ _ r s =>
    simp only [map_add]
    exact r.add s

end Wave
#print axioms random_var
#print axioms bind_expr
#print axioms Wave.fixed_substitution
#print axioms Wave.substitution

end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
