import HigherReconstruction.HHBarCharBiDegree
import HigherReconstruction.DiagonalBiaction

/-! Coordinate-free dg algebra together with a homogeneous basis. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalRight DiagonalDGA DiagonalOrdinary
open scoped TensorProduct
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {p q n : ℤ}
  {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k}
set_option maxHeartbeats 640000

structure Frame (D : RawDG k g) (B : DiagonalDGA.Algebra.{u,max u v} k) where
  encode : ∀ n, B.c.X n →ₗ[k] L k A
  grade : ∀ {p} (x : B.c.X p), Grade g (p-1) (encode p x)
  onto : ∀ {p} {a : L k A}, Grade g (p-1) a → ∃ x : B.c.X p, encode p x = a
  injective : ∀ p, Function.Injective (encode p)
  d : ∀ {p} (x : B.c.X p), encode (p+1) (B.c.d p x) = D.d (encode p x)
  mul : ∀ {p q n} (e : p+q=n) (x : B.c.X p) (y : B.c.X q),
    encode n (B.m e x y) = D.mul (encode p x) (encode q y)

theorem twist_as_sign {M : Type*} [AddCommGroup M] [Module k M] (p : ℤ) (x : M) :
    DiagonalWeights.twist p x = koszulSign k p • x := by
  unfold DiagonalWeights.twist koszulSign
  split
  · rw [one_smul]
  · rw [neg_one_smul]

namespace Frame
variable (F : Frame D B)

def unit : StrictUnit D where
  e := F.encode 0 B.u
  grade := by simpa using F.grade B.u
  closed := by rw [← F.d,B.du,map_zero]
  leftUnit a := by
    induction a using letter_ind with
    | zero => simp
    | add a b h j => rw [map_add,h,j]
    | smul r i h => rw [map_smul,h]
    | basis i =>
      obtain ⟨x,he⟩ := F.onto (p:=g i+1) (a:=letter₀ k i)
        (by rw [add_sub_cancel_right]; exact atom_grade _ _)
      rw [← he,← F.mul (zero_add _),(B.unit x).1]
  rightUnit a := by
    induction a using letter_ind with
    | zero => simp
    | add a b h j => rw [map_add,LinearMap.add_apply,h,j]
    | smul r i h => rw [map_smul,LinearMap.smul_apply,h]
    | basis i =>
      obtain ⟨x,he⟩ := F.onto (p:=g i+1) (a:=letter₀ k i)
        (by rw [add_sub_cancel_right]; exact atom_grade _ _)
      rw [← he,← F.mul (add_zero _),(B.unit x).2]

def l (e : p+q=n) : B.c.X p →ₗ[k] (bar D).X q →ₗ[k] (bar D).X n where
  toFun x := {
    toFun y := ⟨_,first_grade D (F.grade x) y.property e⟩
    map_add' y z := Subtype.ext (map_add (left D _) y.val z.val)
    map_smul' r y := Subtype.ext (map_smul (left D _) r y.val) }
  map_add' x y := LinearMap.ext fun z => Subtype.ext (by
    change left D (F.encode p (x+y)) z.val = _
    rw [map_add,left_add]; rfl)
  map_smul' r x := LinearMap.ext fun z => Subtype.ext (by
    change left D (F.encode p (r • x)) z.val = _
    rw [map_smul,left_smul]; rfl)

def r (e : p+q=n) : (bar D).X p →ₗ[k] B.c.X q →ₗ[k] (bar D).X n where
  toFun x := {
    toFun y := ⟨_,last_grade D (theta_preserves 1 (F.grade y)) x.property e⟩
    map_add' y z := Subtype.ext (by
      change right D (θ g 1 (F.encode q (y+z))) x.val = _
      rw [map_add,map_add,right_add]; rfl)
    map_smul' r y := Subtype.ext (by
      change right D (θ g 1 (F.encode q (r • y))) x.val = _
      rw [map_smul,map_smul,right_smul]; rfl) }
  map_add' x y := LinearMap.ext fun z => Subtype.ext (map_add (right D _) x.val y.val)
  map_smul' r x := LinearMap.ext fun z => Subtype.ext (map_smul (right D _) r x.val)

def bi : Biaction B (bar D) where
  left := F.l
  right := F.r
  unit x := by
    refine ⟨Subtype.ext (F.unit.left_unit x.property.1),Subtype.ext ?_⟩
    change right D (θ g 1 F.unit.e) x.val = x.val
    rw [F.unit.theta,F.unit.right_unit x.property.1]
  assocLeft e d x y z := by
    apply Subtype.ext
    change left D (F.encode _ (B.m e x y)) z.val = _
    rw [F.mul,← left_comp]; rfl
  assocRight e d x y z := by
    apply Subtype.ext
    change right D (θ g 1 (F.encode _ z)) (right D (θ g 1 (F.encode _ y)) x.val) =
      right D (θ g 1 (F.encode _ (B.m rfl y z))) x.val
    rw [right_comp,F.mul,theta_mul]
  commute _ _ _ _ _ := Subtype.ext (left_right D _ _ _).symm
  leibnizLeft {p q n} e x y := by
    rw [twist_as_sign (k:=k)]
    apply Subtype.ext
    change bd D (left D (F.encode p x) y.val) =
      left D (F.encode _ (B.c.d p x)) y.val + koszulSign k p • left D (F.encode p x) (bd D y.val)
    rw [F.d,left_rule D (F.grade x) y.property]
  leibnizRight {p q n} e x y := by
    rw [twist_as_sign (k:=k)]
    apply Subtype.ext
    change bd D (right D (θ g 1 (F.encode q y)) x.val) =
      right D (θ g 1 (F.encode q y)) (bd D x.val) +
      koszulSign k p • right D (θ g 1 (F.encode _ (B.c.d q y))) x.val
    rw [F.d,right_rule D _ x.property]

#print axioms unit
#print axioms bi
end Frame
end HigherReconstruction.Characteristic.DiagonalBar
