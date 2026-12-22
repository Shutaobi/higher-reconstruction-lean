import HigherReconstruction.HHAngularGraphBudget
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
namespace Ordinary
variable {d : ℤ} {p : Pair} {x : Exterior k I}


def fibre (P : Palette k I) (r : ℤ) : Submodule k (L P) where
  carrier := {v | ∀ z, z.2 ≠ r → v z = 0}
  zero_mem' := by intro z _;rfl
  add_mem' := by
    intro u v hu hv z hz
    rw [Finsupp.add_apply,hu z hz,hv z hz,add_zero]
  smul_mem' := by
    intro a u hu z hz
    rw [Finsupp.smul_apply,hu z hz,smul_zero]

theorem fibre_iff {v : L P} : v ∈ fibre P d ↔ ∀ z ∈ v.support, z.2 = d := by
  constructor
  · intro h z hz
    by_contra t
    exact (Finsupp.mem_support_iff.mp hz) (h z t)
  intro h z hz
  exact Finsupp.notMem_support_iff.mp (fun t => hz (h z t))

def tag (w : List (E P)) := (w.map Prod.snd).sum
def label (js : List (Key I)) := (js.map Weight.Key.r).sum

theorem word_gap (w : List (E P)) :
    degree (Taylor.internal P false) w - degree (Taylor.exterior P) w = 2*tag w := by
  induction w with
  | nil => simp [degree,tag]
  | cons a w ih =>
    have h := gap P a
    simp only [degree,tag,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem key_gap (js : List (Key I)) :
    (js.map intChange).sum - (js.map extChange).sum = 2*label js := by
  induction js with
  | nil => simp [label]
  | cons j js ih =>
    have h : intChange j - extChange j = 2*j.r := by
      unfold intChange extChange Geometry.order Weight.arity Weight.deg Weight.exteriorChange Weight.theta
      omega
    simp only [label,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem binary (P : Palette k I) (w : List (E P)) :
    Taylor.mu₀ P w ∈ fibre P (tag w) := by
  match w with
  | [] | [_] | _::_::_::_ =>
    simp only [Taylor.mu₀]
    exact Submodule.zero_mem _
  | [x,y] =>
    rw [Taylor.mu₀]
    apply Submodule.smul_mem
    apply fibre_iff.mpr
    apply homogeneous P ((Hom.basic P x).mul (Hom.basic P y))
    have s := gap P x
    have t := gap P y
    simp only [Prod.fst_add,Prod.snd_add,tag,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

variable [LinearOrder K]

theorem table_grade (A : Program K P) (o : Weight.Labels I) (js : List (Key I)) (w : List (E P)) :
    A.table o js w ∈ fibre P (label js + tag w) := by
  apply fibre_iff.mpr
  intro z hz
  obtain ⟨_,a,b⟩ := A.support o js w z hz
  rw [Taylor.changeInt] at a
  rw [Taylor.changeExt] at b
  have r := gap P z
  have s := word_gap w
  have t := key_gap js
  omega

theorem map_grade (C : Charts K P) (js : List (Key I)) (w : List (E P)) :
    C.map js w ∈ fibre P (label js + tag w) := by
  induction js using List.ofFnRec with
  | _ n j =>
    rw [Charts.map,Grid.Sym.average_at,Pi.smul_apply,Finset.sum_apply]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro π _
    rw [Pi.smul_apply]
    apply Submodule.smul_mem
    have a : label (List.ofFn (j ∘ π)) = label (List.ofFn j) := by
      simp only [label,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
      exact Equiv.sum_comp π (fun i => (j i).r)
    rw [← a]
    exact table_grade _ _ _ _

theorem pair_tag (o : Weight.Labels I) (i j t : Key I) (h : t ∈ support₂ o k i j) :
    t.r = i.r+j.r := by
  have m := (support₂_iff o i j t).mp h
  have e := Grid.Plane.translated o k i j 0 0
  rw [Grid.rise_zero,Grid.rise_zero,zero_add,add_zero] at e
  by_contra a
  exact m (by rw [e,Grid.Plane.read,if_neg (Ne.symm a)])

#print axioms fibre_iff
#print axioms binary
#print axioms table_grade
#print axioms map_grade
#print axioms pair_tag
end Ordinary
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
