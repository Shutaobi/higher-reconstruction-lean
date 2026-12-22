import HigherReconstruction.HHAngularGraphMixed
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

/-! An admissible schedule assigns one finite graph table per arity
and per ordered derivative/exterior profile. In particular the *same*
graph packets, prefactors and orientation apply to all integral
Laurent exponents, not just powers in the polynomial subring. -/

structure Schedule (P : Palette k I) where
  rows : ∀ {b}, (js : Fin (b+1) → Weight.Key I) → (m : ℕ) → List (Atom P js m)
  stable : ∀ {b} (js js' : Fin (b+1) → Weight.Key I),
    (∀ i, (js i).s = (js' i).s) → (∀ i, (js i).e = (js' i).e) →
    ∀ m, (rows js m).map Subtype.val = (rows js' m).map Subtype.val

abbrev Volumes (K : Type z) (k : Type) [Field K] [LinearOrder K] [Field k] :=
  ∀ b m, Measure K k b m

variable {P : Palette k I} [LinearOrder K] (o : Weight.Labels I)
  (μ : Volumes K k) (S : Schedule P)
namespace Schedule

def onKeys (js : Fin (b+1) → Weight.Key I) : Arrays P :=
  fun w => P.basic.repr (mixed o js w.get (μ b w.length) (S.rows js w.length))

theorem unit (js : Fin (b+1) → Weight.Key I) :
    Taylor.norm (P.u,0) (S.onKeys o μ js) := by
  intro w h
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
  rw [onKeys,mixed_unit o js w.get _ _ j hj,map_zero]

theorem support (js : Fin (b+1) → Weight.Key I) (w : List (E P))
    (z : E P) (hz : z ∈ (S.onKeys o μ js w).support) :
    ((List.ofFn js).map Geometry.order).sum =
      (w.length:ℤ) + 2*((List.ofFn js).length:ℤ)-2 ∧
    Taylor.changeInt P false w z = ((List.ofFn js).map intChange).sum ∧
    Taylor.changeExt P w z = ((List.ofFn js).map extChange).sum := by
  have a := mixed_support o js w.get (μ b w.length) (S.rows js w.length) hz
  simpa only [List.ofFn_get,List.map_ofFn,List.sum_ofFn,List.length_ofFn,
    Nat.cast_succ,Function.comp_def] using a

theorem guarded (js : Fin (b+1) → Weight.Key I) (W : ℕ) :
    S.onKeys o μ js ∈ tail P .even (W:ℤ) (depth W (List.ofFn js)) (index (List.ofFn js)) :=
  tail_by_change W _ _ (S.unit o μ js) (S.support o μ js)

def row : List (Weight.Key I) → Arrays P
  | [] => 0
  | j::js => S.onKeys o μ (b:=js.length) (j::js).get

theorem row_tail (js : List (Weight.Key I)) (W : ℕ) :
    S.row o μ js ∈ tail P .even (W:ℤ) (depth W js) (index js) := by
  cases js with
  | nil => exact Submodule.zero_mem _
  | cons j js =>
    have h := S.guarded o μ (b:=js.length) (j::js).get W
    rw [List.ofFn_get] at h
    exact h

theorem row_support (js : List (Weight.Key I)) (w : List (E P))
    (z : E P) (hz : z ∈ (S.row o μ js w).support) :
    (js.map Geometry.order).sum = (w.length:ℤ)+2*(js.length:ℤ)-2 ∧
    Taylor.changeInt P false w z = (js.map intChange).sum ∧
    Taylor.changeExt P w z = (js.map extChange).sum := by
  cases js with
  | nil =>
    rw [row,Pi.zero_apply,Finsupp.support_zero] at hz
    exact (Finset.notMem_empty z hz).elim
  | cons j js =>
    have h := S.support o μ (b:=js.length) (j::js).get w z hz
    rw [List.ofFn_get] at h
    exact h

end Schedule

#print axioms Schedule.unit
#print axioms Schedule.guarded
#print axioms Schedule.row_tail
#print axioms Schedule.row_support
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
