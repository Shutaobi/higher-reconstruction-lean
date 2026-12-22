import HigherReconstruction.D5GeoGradedMultiply

/-! For connective cohomology, a comparison in nonpositive degrees is
a genuine graded comparison in every degree, including products of
mixed positive and negative degrees. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic HigherReconstruction.BarCoderivation
universe u
variable {K : Type u} [Field K] {A L L' : AlgebraDG K}

variable {A' : AlgebraDG K} {i j k : ℤ}

theorem zero_left (y : H L j) (e : i+j=k) : multiply (0 : H L i) y e = 0 := by
  apply embed_injective L k
  rw [embeds,map_zero,map_zero,zero_mul]

theorem zero_right (x : H L i) (e : i+j=k) : multiply x (0 : H L j) e = 0 := by
  apply embed_injective L k
  rw [embeds,map_zero,map_zero,mul_zero]

namespace Nonpositive
variable (f : Nonpositive A A') (h : A.Connective) (h' : A'.Connective)

def prolong (h : A.Connective) (h' : A'.Connective) (n : ℤ) : H A n ≃ₗ[K] H A' n :=
  if hn : n ≤ 0 then f.g n hn else by
    letI := h n (by omega)
    letI := h' n (by omega)
    exact LinearEquiv.ofSubsingleton (R:=K) (H A n) (H A' n)

theorem prolong_eq {n : ℤ} (hn : n ≤ 0) : f.prolong h h' n = f.g n hn := dif_pos hn

def graded : Graded A A' where
  g := f.prolong h h'
  one := by rw [f.prolong_eq h h' le_rfl,f.one]
  mul := by
    intro i j k x y e
    rcases le_or_gt i 0 with hi|hi
    · rcases le_or_gt j 0 with hj|hj
      · have hk : k ≤ 0 := by omega
        rw [f.prolong_eq h h' hi,f.prolong_eq h h' hj,f.prolong_eq h h' hk,f.mul]
      · letI := h j hj
        rw [Subsingleton.elim y 0,zero_right,map_zero,map_zero,zero_right]
    · letI := h i hi
      rw [Subsingleton.elim x 0,zero_left,map_zero,map_zero,zero_left]

theorem graded_eq {n : ℤ} (hn : n ≤ 0) : (f.graded h h').g n = f.g n hn :=
  f.prolong_eq h h' hn

end Nonpositive

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
