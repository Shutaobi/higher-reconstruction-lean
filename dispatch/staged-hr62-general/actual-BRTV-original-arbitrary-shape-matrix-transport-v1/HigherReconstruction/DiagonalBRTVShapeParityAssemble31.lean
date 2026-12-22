import HigherReconstruction.DiagonalBRTVMatrixArrow

/-! The original arbitrary Shape's actual even and odd coordinate
ranges split its full ordinary vector space. This does not reframe
the two literal matrix factorization objects. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe v
variable {A : Type v} [CommRing A]

def shapeParityProjectPart31 (s : Shape) (p : ℤ) :
    (s.idx → A) →ₗ[A] s.part A p where
  toFun x := ⟨fun j => if (p+s.w j)%2=0 then x j else 0, by
    intro j h
    change (if (p+s.w j)%2=0 then x j else 0) = 0
    exact if_neg (by omega)⟩
  map_add' x y := by
    apply Subtype.ext
    funext j
    change (if (p+s.w j)%2=0 then x j+y j else 0) =
      (if (p+s.w j)%2=0 then x j else 0) + (if (p+s.w j)%2=0 then y j else 0)
    by_cases h : (p+s.w j)%2=0
    · rw [if_pos h,if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,if_neg h,zero_add]
  map_smul' a x := by
    apply Subtype.ext
    funext j
    change (if (p+s.w j)%2=0 then a • x j else 0) =
      a • (if (p+s.w j)%2=0 then x j else 0)
    by_cases h : (p+s.w j)%2=0
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,smul_zero]

theorem shapeParityProjectPart_self31 (s : Shape) (p : ℤ) (x : s.part A p) :
    shapeParityProjectPart31 s p x.val = x := by
  apply Subtype.ext
  funext j
  change (if (p+s.w j)%2=0 then x.val j else 0) = x.val j
  by_cases h : (p+s.w j)%2=0
  · rw [if_pos h]
  exact (if_neg h).trans (x.property j (by omega)).symm

theorem shapeParityProjectPart_other31 (s : Shape) (p q : ℤ) (hpq : p%2 ≠ q%2)
    (x : s.part A q) : shapeParityProjectPart31 s p x.val = 0 := by
  apply Subtype.ext
  funext j
  change (if (p+s.w j)%2=0 then x.val j else 0) = 0
  by_cases h : (p+s.w j)%2=0
  · exact (if_pos h).trans (x.property j (by omega))
  exact if_neg h

theorem shapeParityProjectPart_sum31 (s : Shape) (x : s.idx → A) :
    (shapeParityProjectPart31 s 0 x).val + (shapeParityProjectPart31 s (-1) x).val = x := by
  funext j
  change (if (0+s.w j)%2=0 then x j else 0) + (if (-1+s.w j)%2=0 then x j else 0) = x j
  by_cases h : (0+s.w j)%2=0
  · have h' : (-1+s.w j)%2 ≠ 0 := by omega
    rw [if_pos h,if_neg h',add_zero]
  · have h' : (-1+s.w j)%2 = 0 := by omega
    rw [if_neg h,if_pos h',zero_add]

theorem shapeParityLinear_ext31 {M : Type*} [AddCommMonoid M] [Module A M]
    (s : Shape) (f g : (s.idx → A) →ₗ[A] M)
    (h0 : ∀ x : s.part A 0, f x.val = g x.val)
    (h1 : ∀ x : s.part A (-1), f x.val = g x.val) : f = g := by
  apply LinearMap.ext
  intro z
  let x := shapeParityProjectPart31 s 0 z
  let y := shapeParityProjectPart31 s (-1) z
  have e : x.val+y.val=z := shapeParityProjectPart_sum31 s z
  calc
    _ = f (x.val+y.val) := congrArg f e.symm
    _ = g (x.val+y.val) := by rw [map_add,map_add,h0,h1]
    _ = _ := congrArg g e

def shapeParityAssembleLinear31 (s t : Shape)
    (f0 : s.part A 0 →ₗ[A] t.part A 0)
    (f1 : s.part A (-1) →ₗ[A] t.part A (-1)) : (s.idx → A) →ₗ[A] (t.idx → A) :=
  (t.part A 0).subtype.comp (f0.comp (shapeParityProjectPart31 s 0)) +
    (t.part A (-1)).subtype.comp (f1.comp (shapeParityProjectPart31 s (-1)))

theorem shapeParityAssembleLinear_even31 (s t : Shape)
    (f0 : s.part A 0 →ₗ[A] t.part A 0) (f1 : s.part A (-1) →ₗ[A] t.part A (-1))
    (x : s.part A 0) : shapeParityAssembleLinear31 s t f0 f1 x.val = (f0 x).val := by
  change (f0 (shapeParityProjectPart31 s 0 x.val)).val +
    (f1 (shapeParityProjectPart31 s (-1) x.val)).val = _
  rw [shapeParityProjectPart_self31,shapeParityProjectPart_other31 s (-1) 0 (by decide) x,map_zero]
  exact add_zero _

theorem shapeParityAssembleLinear_odd31 (s t : Shape)
    (f0 : s.part A 0 →ₗ[A] t.part A 0) (f1 : s.part A (-1) →ₗ[A] t.part A (-1))
    (x : s.part A (-1)) : shapeParityAssembleLinear31 s t f0 f1 x.val = (f1 x).val := by
  change (f0 (shapeParityProjectPart31 s 0 x.val)).val +
    (f1 (shapeParityProjectPart31 s (-1) x.val)).val = _
  rw [shapeParityProjectPart_self31,shapeParityProjectPart_other31 s 0 (-1) (by decide) x,map_zero]
  exact zero_add _

#print axioms shapeParityProjectPart_sum31
#print axioms shapeParityLinear_ext31
#print axioms shapeParityAssembleLinear_even31
#print axioms shapeParityAssembleLinear_odd31
end HigherReconstruction.PointRecovery.Morita.Z2
end
