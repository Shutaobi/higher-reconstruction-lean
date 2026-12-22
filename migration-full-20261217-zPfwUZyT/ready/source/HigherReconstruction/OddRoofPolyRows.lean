import HigherReconstruction.OddRoofPolyJoint
import HigherReconstruction.OddRoofPolySlot
import HigherReconstruction.OddRoofPolyCross
import HigherReconstruction.OddRoofPolySign
import HigherReconstruction.DiagonalNormalExterior
import HigherReconstruction.DiagonalNormalRead
/-! The divided cell array corresponding to a homogeneous polyvector.
The period in each output is r+η, not r. We move η to the right of
the coefficient exterior letters; the further degree sign compensates
for the convention on the target bar differential. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
open Finset MvPowerSeries
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ExteriorFiniteBasis
variable {k I : Type} [Field k] 
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.Series (Poly)
variable [Fintype I] [DecidableEq I] {n : ℕ}


def orient (z : Labels I) (d : ℤ) (j : Key I) : ℤ :=
  d + eta j.s * (aboveCount z none j.s:ℤ)

def component (z : Labels I) (d a : ℤ) (x : Poly k I) (m : Cell I n)
    (b : ℤ × Finset I) : k :=
  if α m b=a then χ k (orient z d (key m b)) * entry (key m b) x else 0

variable [CharZero k] (z : Labels I)
  {W : ℕ} {d r : ℤ} (x : space k I W (d-1) r) (a : ℤ) (m : Cell I n)
  {b : ℤ × Finset I}

omit [CharZero k] in
theorem component_support (h : component z d a x.val m b ≠ 0) :
    2*b.1+b.2.card=d+(m.count none:ℤ) ∧
    (b.2.card:ℤ)=a+n-(m.count none:ℤ) ∧
    r ≤ -(W:ℤ) * (d-(n:ℤ)) + a := by
  rw [component] at h
  split at h
  · rename_i ha
    have he := fits x (key m b) (right_ne_zero_of_mul h)
    have deg' := he.1
    have wt' : r ≤ wt W (key m b) := he.2
    rw [key_weight _ _ _ he.1,ha] at wt'
    rw [key_deg] at deg'
    unfold α at ha
    exact ⟨by omega,by omega,wt'⟩
  exact False.elim (h rfl)

abbrev Rows (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (d : ℤ) :=
  CellArray (regular (evenBar k I)) I d

def rows : Rows k I d := fun n =>
  ⟨fun m => synth z (d+(m.count none:ℤ)) (component z d a x.val m), by
    intro m
    exact synth_mem z _ (fun _ h => (component_support z x a m h).1)⟩

theorem rows_component (b : ℤ × Finset I) :
    (joint z k).repr ((rows z x a n).val m) b = component z d a x.val m b :=
  synth_apply z _ (fun _ h => (component_support z x a m h).1)

theorem rows_width : (rows z x a n).val m ∈ exteriorPart k I (a+n-(m.count none:ℤ)) := by
  change synth z (d+(m.count none:ℤ)) (component z d a x.val m) ∈ _
  apply Submodule.sum_mem
  intro T _
  let u := basisKey (d+(m.count none:ℤ)) T
  by_cases h : component z d a x.val m u = 0
  · rw [h,zero_smul];exact Submodule.zero_mem _
  apply Submodule.smul_mem
  rw [← (component_support z x a m h).2.1,exterior_nat]
  exact joint_width z u

theorem rows_mask {n : ℕ} (h : ¬r ≤ -(W:ℤ) * (d-(n:ℤ)) + a) :
    rows z x a n = 0 := by
  apply Subtype.ext
  funext m
  apply (joint z k).repr.injective
  change (joint z k).repr ((rows z x a n).val m) = (joint z k).repr 0
  rw [map_zero]
  apply Finsupp.ext
  intro b
  rw [rows_component,Finsupp.zero_apply]
  exact Classical.byContradiction fun hn => h (component_support z x a m hn).2.2

theorem rows_ext {X Y : Rows k I d}
    (h : ∀ n (m : Cell I n) b, (joint z k).repr ((X n).val m) b =
      (joint z k).repr ((Y n).val m) b) : X = Y := by
  funext n
  exact Subtype.ext (funext fun m => (joint z k).repr.injective (Finsupp.ext (h n m)))

theorem rows_add (y : space k I W (d-1) r) : rows z (x+y) a = rows z x a + rows z y a := by
  apply rows_ext z
  intro n m b
  change _ = (joint z k).repr ((rows z x a n).val m + (rows z y a n).val m) b
  rw [map_add,Finsupp.add_apply,rows_component,rows_component,rows_component]
  simp only [component,Submodule.coe_add,map_add,mul_add]
  split <;> simp

theorem rows_scale (c : k) : rows z (c • x) a = c • rows z x a := by
  apply rows_ext z
  intro n m b
  change _ = (joint z k).repr (c • (rows z x a n).val m) b
  rw [map_smul,Finsupp.smul_apply,rows_component,rows_component]
  simp only [component,Submodule.coe_smul_of_tower,map_smul,smul_eq_mul]
  split
  · exact mul_left_comm _ _ _
  rw [mul_zero]

#print axioms component_support
#print axioms rows_component
#print axioms rows_width
#print axioms rows_mask
#print axioms rows_add
#print axioms rows_scale
end HigherReconstruction.OddRoof.DiscChart.Weight.CellLink
