import HigherReconstruction.D5GeoTotalParts

/-! The product on actual homogeneous cohomology and its behavior under
the dg comparison of §4. A representative is used only to define it;
well-definedness and comparison are independent of representative. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide
  HigherReconstruction.Periodic HigherReconstruction.BarCoderivation
universe u
variable {K : Type u} [Field K] {A L L' : AlgebraDG K}

variable {i j n : ℤ}

def multiply (x : H L i) (y : H L j) (e : i+j=n) : H L n :=
  cls L n (product (Function.surjInv (cls_surj L i) x)
    (Function.surjInv (cls_surj L j) y) e)

theorem multiply_cls (a : Cy L i) (b : Cy L j) (e : i+j=n) :
    multiply (cls L i a) (cls L j b) e = cls L n (product a b e) :=
  product_congr e (Function.surjInv_eq (cls_surj L i) (cls L i a))
    (Function.surjInv_eq (cls_surj L j) (cls L j b))

theorem embeds (x : H L i) (y : H L j) (e : i+j=n) :
    embed L n (multiply x y e) = embed L i x * embed L j y := by
  obtain ⟨a,rfl⟩ := cls_surj L i x
  obtain ⟨b,rfl⟩ := cls_surj L j y
  rw [multiply_cls,embed_product]

theorem preserves (f : StrictDG A.W A.d L.W L.d) (x : H A i) (y : H A j) (e : i+j=n) :
    f.onH n (multiply x y e) = multiply (f.onH i x) (f.onH j y) e := by
  obtain ⟨a,rfl⟩ := cls_surj A i x
  obtain ⟨b,rfl⟩ := cls_surj A j y
  rw [multiply_cls,product_map]
  exact (multiply_cls (L:=L) (f.cycles i a) (f.cycles j b) e).symm

variable {A' : AlgebraDG K}

structure Graded (L L' : AlgebraDG K) where
  g : ∀ i, H L i ≃ₗ[K] H L' i
  one : g 0 (cls L 0 (unitCy L)) = cls L' 0 (unitCy L')
  mul : ∀ {i j n : ℤ} (x : H L i) (y : H L j) (e : i+j=n),
    g n (multiply x y e) = multiply (g i x) (g j y) e

structure Nonpositive (A A' : AlgebraDG K) where
  g : ∀ i, i ≤ 0 → H A i ≃ₗ[K] H A' i
  one : g 0 le_rfl (cls A 0 (unitCy A)) = cls A' 0 (unitCy A')
  mul : ∀ {i j n : ℤ} (hi : i ≤ 0) (hj : j ≤ 0) (hn : n ≤ 0)
      (x : H A i) (y : H A j) (e : i+j=n),
    g n hn (multiply x y e) = multiply (g i hi x) (g j hj y) e

namespace Graded
variable (f : Graded L L') (b : Booth A L) (c : Booth A' L')

def lower (i : ℤ) (hi : i ≤ 0) : H A i ≃ₗ[K] H A' i :=
  ((LinearEquiv.ofBijective (b.xi.onH i) (b.comparison i hi)).trans (f.g i)).trans
    (LinearEquiv.ofBijective (c.xi.onH i) (c.comparison i hi)).symm

theorem lower_eq (hi : i ≤ 0) (x : H A i) :
    c.xi.onH i (f.lower b c i hi x) = f.g i (b.xi.onH i x) :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (c.comparison i hi)) _

def restrict : Nonpositive A A' where
  g := f.lower b c
  one := by
    apply (c.comparison 0 le_rfl).injective
    rw [lower_eq,one_map,one_map,f.one]
  mul hi hj hn x y e := by
    apply (c.comparison _ hn).injective
    rw [lower_eq,preserves,preserves,lower_eq,lower_eq,f.mul]

end Graded

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
