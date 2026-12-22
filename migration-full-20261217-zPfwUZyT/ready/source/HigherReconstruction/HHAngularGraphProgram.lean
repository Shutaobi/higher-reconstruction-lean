import HigherReconstruction.HHAngularGraphShift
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

/-! A common-measure angular compiler. We choose the higher
valuation sector before, not after, reading Laurent exponents.
Thus h=0, negative exponents and all keys outside a positive tail
are covered without a special truncation or a division by h. -/

structure Program (K : Type z) [Field K] [LinearOrder K] (P : Palette k I) where
  μ : Volumes K k
  ground : ∀ m, List (Ground k m)
  mixed : Schedule P

namespace Program

variable [LinearOrder K] {P : Palette k I} (A : Program K P) (o : Weight.Labels I)

def geometry : Geometry K k where
  rows m := (A.ground m).map (fun G => G.template A.μ)

def Cubic (l : List (Weight.Key I)) : Prop :=
  ∀ j ∈ l, j.s = ∅ ∧ 3 ≤ j.e.degree

theorem scalar_cubic (W : ℕ) (j : Weight.Key I) (hs : j.s = ∅)
    (e : j.r = 1) (g : 1 ≤ Weight.weight W j.s j.r j.e.degree) : 3 ≤ j.e.degree := by
  simp only [hs,e,Weight.weight,Weight.theta,Weight.eta,Finset.notMem_empty,
    if_false,Finset.card_empty,Nat.cast_zero,sub_zero,mul_one,sub_mul,one_mul] at g
  by_contra! lo
  have r := mul_le_mul_of_nonneg_left (show (j.e.degree:ℤ) ≤ 2 by omega)
    (show 0 ≤ (W:ℤ) by omega)
  rw [mul_comm (W:ℤ) 2] at r
  omega

def higher (l : List (Weight.Key I)) : Arrays P :=
  if Cubic l then CubicSector.shifted A.geometry P l else A.mixed.row o A.μ l

theorem read_cubic (l : List (Weight.Key I)) (W : ℕ)
    (g : ∀ j ∈ l, 1 ≤ Weight.weight W j.s j.r j.e.degree)
    (p : ∀ j ∈ l, j.s=∅ ∧ j.r=1) :
    A.higher o l = A.geometry.pureRow P l := by
  have r : Cubic l := fun j hj => ⟨(p j hj).1,
    scalar_cubic W j (p j hj).1 (p j hj).2 (g j hj)⟩
  rw [higher,if_pos r,CubicSector.neutral_row _ _ _ (fun j hj => (p j hj).2)]

theorem higher_tail (W : ℕ) (l : List (Weight.Key I)) :
    A.higher o l ∈ tail P .even (W:ℤ) (depth W l) (index l) := by
  unfold higher
  split
  · exact CubicSector.guarded A.geometry P l W
  · exact A.mixed.row_tail o A.μ l W

theorem higher_support (l : List (Weight.Key I)) (w : List (E P))
    (z : E P) (h : z ∈ (A.higher o l w).support) :
    (l.map Geometry.order).sum = (w.length:ℤ)+2*(l.length:ℤ)-2 ∧
    Taylor.changeInt P false w z = (l.map intChange).sum ∧
    Taylor.changeExt P w z = (l.map extChange).sum := by
  unfold higher at h
  split at h
  · exact CubicSector.support A.geometry P l w z h
  · exact A.mixed.row_support o A.μ l w z h

theorem cubic_const {js js' : Fin (b+1) → Weight.Key I}
    (hs : ∀ i,(js i).s = (js' i).s) (he : ∀ i,(js i).e = (js' i).e) :
    Cubic (List.ofFn js) ↔ Cubic (List.ofFn js') := by
  constructor
  · intro h j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    rw [← hs,← he]
    exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    rw [hs,he]
    exact h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem cubic_shift {js js' : Fin (b+1) → Weight.Key I}
    (hs : ∀ i,(js i).s = (js' i).s) (he : ∀ i,(js i).e = (js' i).e) :
    (List.ofFn js).map CubicSector.neutral = (List.ofFn js').map CubicSector.neutral := by
  rw [List.map_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_def,CubicSector.neutral,hs,he]

#print axioms geometry
#print axioms scalar_cubic
#print axioms read_cubic
#print axioms higher_tail
#print axioms higher_support
#print axioms cubic_const
#print axioms cubic_shift
end Program
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
