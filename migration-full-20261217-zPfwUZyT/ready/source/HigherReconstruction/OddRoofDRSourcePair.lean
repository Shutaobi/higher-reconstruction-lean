import HigherReconstruction.OddRoofDROrderedSplit

/-! The actual shifted Schouten bracket, on the completed positive
homogeneous source pieces and then on their graded direct sum. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open DiscChart
open scoped DirectSum TensorProduct
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {W : ℕ}
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 120000

abbrev G (r p : ℤ) := Mixed.Grade k I W r p
abbrev V (r : ℤ) := Mixed.Graded k I W r

def onGrade (o : Weight.Labels I) (r s p q : ℤ) :
    G (k:=k) (I:=I) (W:=W) r p →ₗ[k] G (k:=k) (I:=I) (W:=W) s q →ₗ[k]
      G (k:=k) (I:=I) (W:=W) (r+s) (p+q+1) where
  toFun x := ((Weight.χ k p • Weight.br o (p+1) (q+1) x.val).domRestrict
      (Weight.space k I W (q+1) s)).codRestrict (Weight.space k I W ((p+q+1)+1) (r+s))
      (fun y => by
        have h := (Weight.space k I W ((p+1)+(q+1)) (r+s)).smul_mem (Weight.χ k p)
          (Weight.bracket_space o x.property y.property)
        simpa only [LinearMap.domRestrict_apply,LinearMap.smul_apply,
          show (p+q+1)+1 = (p+1)+(q+1) by omega] using h)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change Weight.χ k p • Weight.br o (p+1) (q+1) (x.val+y.val) z.val = _
    rw [map_add,LinearMap.add_apply,smul_add]
    rfl
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change Weight.χ k p • Weight.br o (p+1) (q+1) (a • x.val) y.val = _
    rw [map_smul,LinearMap.smul_apply,smul_comm]
    rfl

theorem onGrade_at (o : Weight.Labels I) {r s p q : ℤ}
    (x : G (k:=k) (I:=I) (W:=W) r p) (y : G (k:=k) (I:=I) (W:=W) s q) :
    ((onGrade o r s p q x y).val) =
      Weight.χ k p • Weight.br o (p+1) (q+1) x.val y.val := rfl

theorem onGrade_letter (o : Weight.Labels I) {r s p q : ℤ}
    (x : G (k:=k) (I:=I) (W:=W) r p) (y : G (k:=k) (I:=I) (W:=W) s q) :
    ((p+q+1), (onGrade o r s p q x y).val) =
      Shift.binary o (p,x.val) (q,y.val) := rfl

def onRight (o : Weight.Labels I) {r s p : ℤ} (x : G (k:=k) (I:=I) (W:=W) r p) :
    V (k:=k) (I:=I) (W:=W) s →ₗ[k] V (k:=k) (I:=I) (W:=W) (r+s) :=
  DirectSum.toModule k ℤ _ (fun q => (Mixed.includeGrade (r+s) (p+q+1)).comp
    (onGrade o r s p q x))

@[simp] theorem onRight_at (o : Weight.Labels I) {r s p q : ℤ}
    (x : G (k:=k) (I:=I) (W:=W) r p) (y : G (k:=k) (I:=I) (W:=W) s q) :
    onRight o x (Mixed.includeGrade s q y) =
      Mixed.includeGrade (r+s) (p+q+1) (onGrade o r s p q x y) :=
  DirectSum.toModule_lof (φ:=fun q => (Mixed.includeGrade (r+s) (p+q+1)).comp
    (onGrade o r s p q x)) k q y

def onLeft (o : Weight.Labels I) (r s p : ℤ) :
    G (k:=k) (I:=I) (W:=W) r p →ₗ[k]
      V (k:=k) (I:=I) (W:=W) s →ₗ[k] V (k:=k) (I:=I) (W:=W) (r+s) where
  toFun := onRight o
  map_add' x y := by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro z
    change onRight o (x+y) (Mixed.includeGrade s q z) =
      onRight o x (Mixed.includeGrade s q z) + onRight o y (Mixed.includeGrade s q z)
    rw [onRight_at,onRight_at,onRight_at,map_add,LinearMap.add_apply,map_add]
  map_smul' a x := by
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro z
    change onRight (s:=s) o (a • x) (Mixed.includeGrade s q z) =
      (a • onRight (s:=s) o x (Mixed.includeGrade s q z) : V (k:=k) (I:=I) (W:=W) (r+s))
    rw [onRight_at,onRight_at,map_smul,LinearMap.smul_apply,map_smul]

def graded (o : Weight.Labels I) (r s : ℤ) :
    V (k:=k) (I:=I) (W:=W) r →ₗ[k] V (k:=k) (I:=I) (W:=W) s →ₗ[k]
      V (k:=k) (I:=I) (W:=W) (r+s) :=
  DirectSum.toModule k ℤ _ (onLeft o r s)

theorem graded_at (o : Weight.Labels I) {r s p q : ℤ}
    (x : G (k:=k) (I:=I) (W:=W) r p) (y : G (k:=k) (I:=I) (W:=W) s q) :
    graded o r s (Mixed.includeGrade r p x) (Mixed.includeGrade s q y) =
      Mixed.includeGrade (r+s) (p+q+1) (onGrade o r s p q x y) := by
  rw [graded,show Mixed.includeGrade r p =
    DirectSum.lof k ℤ (G (k:=k) (I:=I) (W:=W) r) p from rfl,DirectSum.toModule_lof]
  exact onRight_at o x y

#print axioms onGrade_at
#print axioms onGrade_letter
#print axioms graded_at
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair

