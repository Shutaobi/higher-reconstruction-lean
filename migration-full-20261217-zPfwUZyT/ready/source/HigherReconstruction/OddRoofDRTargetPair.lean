import HigherReconstruction.OddRoofDRTargetUnary
import HigherReconstruction.OddRoofDR

/-! Literal shifted normalized target bracket in homogeneous grades and
on the genuine graded direct sums, preserving full input depth. -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 90000
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetPair
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open scoped DirectSum TensorProduct Classical
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)
abbrev G (r p : ℤ) := ↥(tail P .even (W:ℤ) r (p+1))
abbrev A (r : ℤ) := ⨁ p : ℤ, G P W r p

def letter (r p : ℤ) : G P W r p →ₗ[k] A P W r :=
  DirectSum.lof k ℤ (G P W r) p

def onGrade (r s p q : ℤ) :
    G P W r p →ₗ[k] G P W s q →ₗ[k] G P W (r+s) (p+q+1) where
  toFun x := ((Weight.χ k p • bracketL (wt false P.g) (p+1) (q+1) x.val).domRestrict
      (tail P .even (W:ℤ) s (q+1))).codRestrict (tail P .even (W:ℤ) (r+s) ((p+q+1)+1))
      (fun y => by
        have h := (tail P .even (W:ℤ) (r+s) ((p+1)+(q+1))).smul_mem (Weight.χ k p)
          (tail_bracket P x.property y.property)
        simpa only [LinearMap.domRestrict_apply,LinearMap.smul_apply,bracketL_eval,
          show (p+q+1)+1 = (p+1)+(q+1) by omega] using h)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change Weight.χ k p • bracketL (wt false P.g) (p+1) (q+1) (x.val+y.val) z.val = _
    rw [map_add,LinearMap.add_apply,smul_add]
    rfl
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change Weight.χ k p • bracketL (wt false P.g) (p+1) (q+1) (a • x.val) y.val = _
    rw [map_smul,LinearMap.smul_apply,smul_comm]
    rfl

theorem onGrade_at {r s p q : ℤ} (x : G P W r p) (y : G P W s q) :
    (onGrade P W r s p q x y).val = Weight.χ k p • br P .even (p+1) (q+1) x.val y.val := by
  change Weight.χ k p • bracketL (wt false P.g) (p+1) (q+1) x.val y.val = _
  rw [bracketL_eval]
  rfl

def onRight {r s p : ℤ} (x : G P W r p) : A P W s →ₗ[k] A P W (r+s) :=
  DirectSum.toModule k ℤ _ (fun q =>
    (letter P W (r+s) (p+q+1)).comp (onGrade P W r s p q x))

@[simp] theorem onRight_at {r s p q : ℤ} (x : G P W r p) (y : G P W s q) :
    onRight P W x (letter P W s q y) = letter P W (r+s) (p+q+1) (onGrade P W r s p q x y) :=
  DirectSum.toModule_lof (φ:=fun q => (letter P W (r+s) (p+q+1)).comp (onGrade P W r s p q x)) k q y

def onLeft (r s p : ℤ) : G P W r p →ₗ[k] A P W s →ₗ[k] A P W (r+s) where
  toFun := onRight P W
  map_add' x y := by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro z
    change onRight P W (x+y) (letter P W s q z) =
      onRight P W x (letter P W s q z) + onRight P W y (letter P W s q z)
    rw [onRight_at,onRight_at,onRight_at,map_add,LinearMap.add_apply,map_add]
  map_smul' a x := by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro z
    change onRight P W (a • x) (letter P W s q z) =
      (a • onRight P W (s:=s) x (letter P W s q z) : A P W (r+s))
    rw [onRight_at,onRight_at,map_smul,LinearMap.smul_apply,map_smul]

def graded (r s : ℤ) : A P W r →ₗ[k] A P W s →ₗ[k] A P W (r+s) :=
  DirectSum.toModule k ℤ _ (onLeft P W r s)

theorem graded_at {r s p q : ℤ} (x : G P W r p) (y : G P W s q) :
    graded P W r s (letter P W r p x) (letter P W s q y) =
      letter P W (r+s) (p+q+1) (onGrade P W r s p q x y) := by
  rw [graded,show letter P W r p = DirectSum.lof k ℤ (G P W r) p from rfl,DirectSum.toModule_lof]
  exact onRight_at P W x y

#print axioms onGrade_at
#print axioms graded_at
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetPair
