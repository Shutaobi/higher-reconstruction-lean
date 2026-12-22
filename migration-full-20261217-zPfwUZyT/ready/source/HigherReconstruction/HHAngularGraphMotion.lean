import HigherReconstruction.HHAngularGraphGrid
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

/-! Polynomial motion under *simultaneous* integral period shifts:
nested operators can share variables. The exponents below are genuine
integer polynomials, not additional finite-support hypotheses. -/

abbrev Move (J : Type) := MvPolynomial J ℤ
abbrev Var (J : Type) := J → ℤ
abbrev L (P : Palette k I) := Letters k (E P)
open MvPolynomial

def Scalar (f : Var J → k) : Prop :=
  ∃ p : MvPolynomial J k, ∀ z, f z = atZ z p

namespace Scalar
variable {f g : Var J → k}

theorem fixed (c : k) : Scalar (fun _ : Var J => c) :=
  ⟨C c,fun z => by rw [atZ,eval_C]⟩

theorem int (a : Move J) : Scalar (fun z => (eval z a:k)) := by
  refine ⟨MvPolynomial.map (Int.castRingHom k) a,?_⟩
  intro z
  rw [atZ,eval_map]
  exact eval₂_comp_left (Int.castRingHom k) (RingHom.id ℤ) z a

theorem add (a : Scalar f) (b : Scalar g) : Scalar (fun z => f z + g z) := by
  obtain ⟨p,m⟩ := a
  obtain ⟨q,n⟩ := b
  exact ⟨p+q,fun z => by dsimp only;rw [m,n,atZ,atZ,atZ,map_add]⟩

theorem mul (a : Scalar f) (b : Scalar g) : Scalar (fun z => f z * g z) := by
  obtain ⟨p,m⟩ := a
  obtain ⟨q,n⟩ := b
  exact ⟨p*q,fun z => by dsimp only;rw [m,n,atZ,atZ,atZ,map_mul]⟩

end Scalar

def Wave (P : Palette k I) (a : Move J) (f : Var J → L P) : Prop :=
  ∃ g : Var J → Exterior k I, Law g ∧ ∀ z, f z = Unfold.shift (eval z a) (P.basic.repr (g z))

namespace Wave
variable {a b : Move J} {f g : Var J → L P}

theorem zero (P : Palette k I) (a : Move J) : Wave P a (fun _ => 0) :=
  ⟨_,Law.constant 0,fun _ => by rw [map_zero,map_zero]⟩

theorem fixed (P : Palette k I) (a : Move J) (x : L P) :
    Wave P a (fun z => Unfold.shift (eval z a) x) :=
  ⟨_,Law.constant (P.basic.repr.symm x),fun _ => by rw [LinearEquiv.apply_symm_apply]⟩

theorem add (u : Wave P a f) (v : Wave P a g) : Wave P a (fun z => f z + g z) := by
  obtain ⟨x,xp,e⟩ := u
  obtain ⟨y,yp,h⟩ := v
  exact ⟨_,xp.plus yp,fun z => by dsimp only;rw [e,h,map_add,map_add]⟩

theorem scale {r : Var J → k} (u : Wave P a f) (v : Scalar r) :
    Wave P a (fun z => r z • f z) := by
  obtain ⟨x,xp,e⟩ := u
  obtain ⟨q,h⟩ := v
  exact ⟨_,xp.scale q,fun z => by dsimp only;rw [e,h,map_smul,map_smul]⟩

theorem mul (u : Wave P a f) (r : k) : Wave P a (fun z => r • f z) := u.scale (Scalar.fixed r)

theorem sub (u : Wave P a f) (v : Wave P a g) : Wave P a (fun z => f z - g z) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using u.add (v.mul (-1))

theorem family {B : Type*} (s : Finset B) {t : B → Var J → L P}
    (h : ∀ i ∈ s, Wave P a (t i)) :
    Wave P a (fun z => ∑ i ∈ s,t i z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero P a
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem listed {B : Type*} (s : List B) (t : B → Var J → L P)
    (h : ∀ i ∈ s, Wave P a (t i)) :
    Wave P a (fun z => (s.map fun i => t i z).sum) := by
  induction s with
  | nil => exact zero P a
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i List.mem_cons_self).add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem unique (u : Wave P a f)
    (e : ∀ z : J → ℕ, f (fun i => (z i:ℤ)) = 0) (z : Var J) :
    f z = 0 := by
  obtain ⟨x,xp,h⟩ := u
  have x0 (v : J → ℕ) : x (fun i => (v i:ℤ)) = 0 := by
    have r := e v
    rw [h] at r
    have l := congrArg (Unfold.shift (-(eval (fun i => (v i:ℤ)) a)) (k:=k) (B:=P.S)) r
    rw [shift_join,add_neg_cancel,shift_zero,map_zero] at l
    exact P.basic.repr.injective (l.trans (map_zero P.basic.repr).symm)
  rw [h,xp.identically P x0,map_zero,map_zero]

theorem extend (u : Wave P a f) (v : Wave P a g)
    (e : ∀ z : J → ℕ, f (fun i => (z i:ℤ)) = g (fun i => (z i:ℤ))) (z : Var J) :
    f z = g z := sub_eq_zero.mp ((u.sub v).unique (fun r => sub_eq_zero.mpr (e r)) z)

end Wave

#print axioms Scalar.int
#print axioms Wave.scale
#print axioms Wave.family
#print axioms Wave.listed
#print axioms Wave.extend
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
