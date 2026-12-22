import HigherReconstruction.HHCellGrade
import HigherReconstruction.HHCellTail

/-!
# Cycles and boundaries of a dg left module

The right action over the opposite side is kept explicit, including
the sign on the primitive when the left degree-zero factor is exact.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarMarked BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

open HHArityCone.Opposite
variable (V : Target (oppositeSide P) X)

def Z (i : ℤ) : Submodule k X := V.weight i ⊓ LinearMap.ker V.δ

def boundary (i : ℤ) : V.weight (i-1) →ₗ[k] Z V i where
  toFun x := ⟨V.δ x.val, by
    constructor
    · simpa only [sub_add_cancel] using V.δ_grade _ _ x.property
    · exact V.square x.val⟩
  map_add' x y := Subtype.ext (map_add V.δ _ _)
  map_smul' c x := Subtype.ext (map_smul V.δ c _)

abbrev H (i : ℤ) := Z V i ⧸ LinearMap.range (boundary V i)

def cls (i : ℤ) : Z V i →ₗ[k] H V i := (LinearMap.range (boundary V i)).mkQ

theorem cls_zero {i : ℤ} (x : Z V i) :
    cls V i x = 0 ↔ ∃ y ∈ V.weight (i-1), V.δ y = x.val := by
  rw [cls,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y.val,y.property,congrArg Subtype.val h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨⟨y,hy⟩,Subtype.ext h⟩

theorem cls_surjective (i : ℤ) : Function.Surjective (cls V i) :=
  Submodule.mkQ_surjective _

theorem exact_iff (j : ℤ) :
    ExactFrom V j ↔ ∀ i, j ≤ i → ∀ z : H V i, z = 0 := by
  constructor
  · intro e i hi z
    obtain ⟨x,rfl⟩ := cls_surjective V i z
    exact (cls_zero V x).mpr (e _ hi x.val x.property.1 x.property.2)
  · intro e i hi x hx dx
    let z : Z V i := ⟨x,hx,dx⟩
    exact (cls_zero V z).mp (e i hi _)

def left (a : P.weight 0) : X →ₗ[k] X := V.action.act (toOpposite P a.val)

theorem left_wt {i : ℤ} {x : X} (a : P.weight 0) (hx : x ∈ V.weight i) :
    left V a x ∈ V.weight i := by
  simpa only [add_zero] using V.act_weight hx (op_grade P a.property)

theorem left_d {i : ℤ} {x : X} (a : P.weight 0) (hx : x ∈ V.weight i) :
    V.δ (left V a x) = left V a (V.δ x) := by
  rw [left,V.leibniz i _ hx,← toOpposite_dQ,HHSemi.dQ_zero P a.property,
    map_zero,map_zero,LinearMap.zero_apply,smul_zero,add_zero]

def leftZ (i : ℤ) (a : P.weight 0) : Z V i →ₗ[k] Z V i where
  toFun z := ⟨left V a z.val, by
    constructor
    · exact left_wt V a z.property.1
    · change V.δ _ = 0
      rw [left_d V a z.property.1,LinearMap.mem_ker.mp z.property.2,map_zero]⟩
  map_add' z z' := Subtype.ext (map_add (left V a) _ _)
  map_smul' c z := Subtype.ext (map_smul (left V a) c _)

def leftH (i : ℤ) (a : P.weight 0) : H V i →ₗ[k] H V i :=
  (LinearMap.range (boundary V i)).mapQ (LinearMap.range (boundary V i)) (leftZ V i a) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,left_wt V a x.property⟩,Subtype.ext (left_d V a x.property)⟩)

theorem left_apply (i : ℤ) (a : P.weight 0) (z : Z V i) :
    leftH V i a (cls V i z) = cls V i (leftZ V i a z) := rfl

theorem left_exact (i : ℤ) (a : P.weight 0)
    {y : Q} (hy : y ∈ P.weight (-1)) (e : P.dQ y = a.val) (x : H V i) :
    leftH V i a x = 0 := by
  obtain ⟨z,rfl⟩ := cls_surjective V i x
  rw [left_apply,cls_zero]
  refine ⟨koszulSign k i • V.action.act (toOpposite P y) z.val,?_,?_⟩
  · rw [sub_eq_add_neg]
    exact Submodule.smul_mem _ _ (V.act_weight z.property.1 (op_grade P hy))
  · rw [map_smul,V.leibniz i _ z.property.1,← toOpposite_dQ,e,LinearMap.mem_ker.mp z.property.2,
       map_zero,zero_add,sign_smul_involutive]
    rfl

end
end HigherReconstruction.HHCells
