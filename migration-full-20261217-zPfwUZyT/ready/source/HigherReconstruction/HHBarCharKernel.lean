import HigherReconstruction.HHBarCharBracket

/-!
# §2.3, lines 726–731: characteristic kernel and strict constants

Evaluation at the empty tensor is an actual linear map on the two
cohomology quotients. Its kernel consists exactly of classes admitting
representatives with positive arity, so it is closed under the bracket.
No assertion about the image for a particular algebra is an input here.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}

namespace AlgebraBar
set_option maxHeartbeats 420000

variable (B : AlgebraBar k g)

def prim (k : Type*) [Field k] (g : A → ℤ) (p : ℤ) : Submodule k (Words k A) :=
  Homogeneous k g p ⊓ LinearMap.range letter

theorem b_prim {x : Words k A} (hx : x ∈ prim k g p) : B.b x ∈ prim k g (p+1) := by
  refine ⟨B.form.grade hx.1,corestrict (B.b x),primitive_letter ?_⟩
  obtain ⟨y,hy⟩ := hx.2
  rw [← hy,B.form.2.apply,deconcat_letter,map_add,map_add,
    TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
    LinearMap.id_apply,LinearMap.id_apply,B.uncurved,signOp_one,
    TensorProduct.zero_tmul,TensorProduct.tmul_zero,zero_add,add_zero]

def pointCycles (p : ℤ) : Submodule k (Words k A) := prim k g p ⊓ LinearMap.ker B.b

def pointBoundaries (p : ℤ) : Submodule k (B.pointCycles p) :=
  ((prim k g (p-1)).map B.b).comap (B.pointCycles p).subtype

abbrev H (p : ℤ) := modBound (k:=k) (T:=B.pointCycles p) (B.pointBoundaries p)

theorem prim_form {D : Op k A} (h : Form g p D) : D 1 ∈ prim k g p :=
  ⟨h.empty_grade,corestrict (D 1),h.empty⟩

def empty (p : ℤ) : B.cycles p →ₗ[k] B.pointCycles p where
  toFun x := ⟨x.val 1,prim_form x.property.1,by
    have e : B.diff p x.val = 0 := x.property.2
    change B.b (x.val 1) = 0
    rw [← B.diff_empty p x.val,e,LinearMap.zero_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def point (p : ℤ) : B.pointCycles p →ₗ[k] B.H p where
  toFun x := Quotient.mk _ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem point_eq {p : ℤ} (x y : B.pointCycles p) :
    B.point p x = B.point p y ↔ x-y ∈ B.pointBoundaries p := by
  have h := Submodule.quotientRel_def (R:=k) (M:=B.pointCycles p) (B.pointBoundaries p) (x:=x) (y:=y)
  exact ⟨fun e => h.mp (Quotient.exact e),fun e => Quotient.sound (h.mpr e)⟩

theorem empty_exact {x : B.cycles p} (h : x ∈ B.boundaries p) :
    B.empty p x ∈ B.pointBoundaries p := by
  obtain ⟨D,hD,e⟩ := h
  change B.diff (p-1) D = x.val at e
  refine ⟨D 1,prim_form hD,?_⟩
  change B.b (D 1) = x.val 1
  rw [← B.diff_empty (p-1) D,e]

def chi (p : ℤ) : B.HH p →ₗ[k] B.H p where
  toFun := Quotient.lift (fun x => B.point p (B.empty p x)) (by
    intro x y h
    apply (B.point_eq _ _).mpr
    rw [← map_sub]
    exact B.empty_exact ((B.cls_eq x y).mp (Quotient.sound h)))
  map_add' x y := by
    obtain ⟨u,rfl⟩ := B.cls_surjective p x
    obtain ⟨v,rfl⟩ := B.cls_surjective p y
    rw [← map_add]
    change B.point p (B.empty p (u+v)) = B.point p (B.empty p u) + B.point p (B.empty p v)
    rw [map_add,map_add]
  map_smul' c x := by
    obtain ⟨u,rfl⟩ := B.cls_surjective p x
    rw [← map_smul]
    change B.point p (B.empty p (c • u)) = c • B.point p (B.empty p u)
    rw [map_smul,map_smul]

theorem chi_mk (x : B.cycles p) :
    B.chi p (B.cls p x) = B.point p (B.empty p x) := rfl

theorem chi_zero (x : B.cycles p) : B.chi p (B.cls p x) = 0 ↔
    ∃ z ∈ prim k g (p-1), B.b z = x.val 1 := by
  erw [chi_mk,← map_zero (B.point p),B.point_eq,sub_zero]
  rfl

theorem positive_iff (c : B.HH p) : B.chi p c = 0 ↔
    ∃ x : B.cycles p, B.cls p x = c ∧ x.val 1 = 0 := by
  constructor
  · obtain ⟨x,rfl⟩ := B.cls_surjective p c
    intro e
    obtain ⟨z,⟨gz,y,ey⟩,ez⟩ := (B.chi_zero x).mp e
    let D := put g (p-1) y
    have f : Form g (p-1) D := put_form g (p-1) y (by rw [ey]; exact gz)
    let w : B.cycles p := ⟨B.diff (p-1) D,B.boundary_mem f⟩
    have zw : B.cls p w = 0 := (B.cls_zero w).mpr ⟨D,f,rfl⟩
    refine ⟨x-w,by
      refine (map_sub (B.cls p) x w).trans ?_
      rw [zw,sub_zero],?_⟩
    change x.val 1 - B.diff (p-1) (put g (p-1) y) 1 = 0
    rw [B.diff_empty,put_one,ey,ez,sub_self]
  · rintro ⟨x,rfl,e⟩
    exact (B.chi_zero x).mpr ⟨0,Submodule.zero_mem _,by rw [e,map_zero]⟩

theorem kernel_closed {x : B.HH p} {y : B.HH q}
    (hx : B.chi p x = 0) (hy : B.chi q y = 0) : B.chi (p+q) (B.bracket p q x y) = 0 := by
  obtain ⟨a,rfl,ea⟩ := (B.positive_iff x).mp hx
  obtain ⟨c,rfl,ec⟩ := (B.positive_iff y).mp hy
  refine (B.positive_iff _).mpr ⟨B.chainBracket p q a c,(B.bracket_mk a c).symm,?_⟩
  rw [chainBracket_val,comm,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,ec,ea,map_zero,map_zero,smul_zero,sub_zero]

theorem strict_constants {x : B.cycles p} {y : B.cycles q}
    {v w : Letters k A} (ex : x.val = put g p v) (ey : y.val = put g q w) :
    B.bracket p q (B.cls p x) (B.cls q y) = 0 := by
  have hx : Form g p x.val := x.property.1
  have hy : Form g q y.val := y.property.1
  have gx := hx.empty_grade
  have gy := hy.empty_grade
  rw [ex,put_one] at gx
  rw [ey,put_one] at gy
  have z : B.chainBracket p q x y = 0 := by
    apply Subtype.ext
    rw [chainBracket_val,ex,ey,constants_commute g p q v w gx gy]
    rfl
  rw [bracket_mk,z,map_zero]

#print axioms chi
#print axioms positive_iff
#print axioms kernel_closed
#print axioms strict_constants
end AlgebraBar
end HigherReconstruction.Characteristic
