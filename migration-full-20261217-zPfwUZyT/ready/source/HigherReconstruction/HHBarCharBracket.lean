import HigherReconstruction.HHBarCharComplex

/-!
# §2.3: the commutator descends to actual quotient groups

Both arguments are checked on coboundaries; no well-definedness of
the bracket on cohomology is assumed.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}

namespace AlgebraBar

variable (B : AlgebraBar k g)

def chainBracket (p q : ℤ) : B.cycles p →ₗ[k] B.cycles q →ₗ[k] B.cycles (p+q) :=
  LinearMap.mk₂ k (fun x y => ⟨comm p q x.val y.val, B.bracket_mem x y⟩)
    (by
      intro x y z
      apply Subtype.ext
      change comm p q (x.val+y.val) z.val = comm p q x.val z.val + comm p q y.val z.val
      rw [comm,comm,comm,LinearMap.add_comp,LinearMap.comp_add,smul_add]; abel)
    (by
      intro c x z
      apply Subtype.ext
      change comm p q (c • x.val) z.val = c • comm p q x.val z.val
      rw [comm,comm,LinearMap.smul_comp,LinearMap.comp_smul,
        smul_comm (koszulSign k (p*q)) c,smul_sub])
    (by
      intro x y z
      apply Subtype.ext
      change comm p q x.val (y.val+z.val) = comm p q x.val y.val + comm p q x.val z.val
      rw [comm,comm,comm,LinearMap.add_comp,LinearMap.comp_add,smul_add]; abel)
    (by
      intro c x z
      apply Subtype.ext
      change comm p q x.val (c • z.val) = c • comm p q x.val z.val
      rw [comm,comm,LinearMap.smul_comp,LinearMap.comp_smul,
        smul_comm (koszulSign k (p*q)) c,smul_sub])

theorem chainBracket_val (x : B.cycles p) (y : B.cycles q) :
    (B.chainBracket p q x y).val = comm p q x.val y.val := rfl

theorem chainBracket_boundary_left (x : B.cycles p) (hx : x ∈ B.boundaries p) (y : B.cycles q) :
    B.chainBracket p q x y ∈ B.boundaries (p+q) := by
  obtain ⟨D,hD,e⟩ := hx
  change B.diff (p-1) D = x.val at e
  have h : Form g (p-1) D := hD
  have hy : Form g q y.val := y.property.1
  have dy : B.diff q y.val = 0 := y.property.2
  refine ⟨comm (p-1) q D y.val,?_,?_⟩
  · rw [show p+q-1=p-1+q by omega]
    exact h.comm hy
  · change B.diff (p+q-1) _ = comm p q x.val y.val
    rw [show p+q-1=p-1+q by omega,diff_comm,e,dy,sub_add_cancel]
    simp [comm]

theorem chainBracket_boundary_right (x : B.cycles p) (y : B.cycles q) (hy : y ∈ B.boundaries q) :
    B.chainBracket p q x y ∈ B.boundaries (p+q) := by
  obtain ⟨D,hD,e⟩ := hy
  change B.diff (q-1) D = y.val at e
  have h : Form g (q-1) D := hD
  have hx : Form g p x.val := x.property.1
  have dx : B.diff p x.val = 0 := x.property.2
  refine ⟨koszulSign k p • comm p (q-1) x.val D,?_,?_⟩
  · rw [show p+q-1=p+(q-1) by omega]
    exact Submodule.smul_mem _ _ (hx.comm h)
  · change B.diff (p+q-1) _ = comm p q x.val y.val
    rw [show p+q-1=p+(q-1) by omega,map_smul,diff_comm,e,dx,sub_add_cancel]
    simp [comm,smul_smul,sign_square]


def cls (p : ℤ) : B.cycles p →ₗ[k] B.HH p where
  toFun x := Quotient.mk _ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cls_surjective (p : ℤ) : Function.Surjective (B.cls p) := by
  intro z
  induction z using Quotient.inductionOn with
  | _ x => exact ⟨x,rfl⟩

theorem cls_eq {p : ℤ} (x y : B.cycles p) :
    B.cls p x = B.cls p y ↔ x-y ∈ B.boundaries p := by
  have h := Submodule.quotientRel_def (R:=k) (M:=B.cycles p) (B.boundaries p) (x:=x) (y:=y)
  exact ⟨fun e => h.mp (Quotient.exact e),fun e => Quotient.sound (h.mpr e)⟩

theorem cls_zero {p : ℤ} (x : B.cycles p) :
    B.cls p x = 0 ↔ ∃ D : Op k A, Form g (p-1) D ∧ B.diff (p-1) D = x.val := by
  rw [← map_zero (B.cls p),B.cls_eq]
  erw [sub_zero x]; rfl

def bracket (p q : ℤ) : B.HH p → B.HH q → B.HH (p+q) :=
  Quotient.lift₂ (fun x y => B.cls (p+q) (B.chainBracket p q x y)) (by
    intro x y u v e f
    have ex : x-u ∈ B.boundaries p := (B.cls_eq x u).mp (Quotient.sound e)
    have ey : y-v ∈ B.boundaries q := (B.cls_eq y v).mp (Quotient.sound f)
    have L := B.chainBracket_boundary_left _ ex y
    have R := B.chainBracket_boundary_right u _ ey
    rw [show B.chainBracket p q (x-u) y = B.chainBracket p q x y - B.chainBracket p q u y from
      Subtype.ext (comm_sub_left p q x.val u.val y.val)] at L
    rw [show B.chainBracket p q u (y-v) = B.chainBracket p q u y - B.chainBracket p q u v from
      Subtype.ext (comm_sub_right p q u.val y.val v.val)] at R
    exact ((B.cls_eq _ _).mpr L).trans ((B.cls_eq _ _).mpr R))

theorem bracket_mk (x : B.cycles p) (y : B.cycles q) :
    B.bracket p q (B.cls p x) (B.cls q y) =
      B.cls (p+q) (B.chainBracket p q x y) := rfl

#print axioms chainBracket_boundary_left
#print axioms chainBracket_boundary_right
#print axioms bracket
end AlgebraBar
end HigherReconstruction.Characteristic
