import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Identity-zero transfers along actual isomorphisms in the old
literal H⁰ category. The two zero product rules are proved with the
same degree-zero quotient and literal composition. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (cls cls_pick pick)
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
set_option maxRecDepth 4300

private theorem originalHZero_degreeZero_zero31 (A B : S) :
    degreeZero (0 : L.ZMap A B 0) = 0 :=
  map_zero (cls (L.hom A B) 0)

theorem originalHZero_literal_comp_zero31 {A B C : S} (g : L.Hom B C 0) :
    L.comp (zero_add (0:ℤ)) g (0 : L.Hom A B 0) = 0 := by
  let x := pick (L.hom B C) 0 g
  let y : L.ZMap A B 0 := 0
  have hx : degreeZero x = g := cls_pick g
  have hy : degreeZero y = 0 := originalHZero_degreeZero_zero31 L A B
  have hprod : L.zcomp (zero_add (0:ℤ)) x y = 0 := by
    apply Subtype.ext
    exact map_zero (L.m (zero_add (0:ℤ)) x.val)
  calc
    _ = L.comp (zero_add (0:ℤ)) (degreeZero x) (degreeZero y) :=
      congrArg₂ (L.comp (zero_add (0:ℤ))) hx.symm hy.symm
    _ = degreeZero (L.zcomp (zero_add (0:ℤ)) x y) := L.comp_cls (zero_add (0:ℤ)) x y
    _ = _ := (congrArg degreeZero hprod).trans (originalHZero_degreeZero_zero31 L A C)

theorem originalHZero_literal_zero_comp31 {A B C : S} (f : L.Hom A B 0) :
    L.comp (zero_add (0:ℤ)) (0 : L.Hom B C 0) f = 0 := by
  let x : L.ZMap B C 0 := 0
  let y := pick (L.hom A B) 0 f
  have hx : degreeZero x = 0 := originalHZero_degreeZero_zero31 L B C
  have hy : degreeZero y = f := cls_pick f
  have hprod : L.zcomp (zero_add (0:ℤ)) x y = 0 := by
    apply Subtype.ext
    change (L.m (zero_add (0:ℤ)) (0 : (L.hom B C).X 0)) y.val = 0
    rw [map_zero,LinearMap.zero_apply]
  calc
    _ = L.comp (zero_add (0:ℤ)) (degreeZero x) (degreeZero y) :=
      congrArg₂ (L.comp (zero_add (0:ℤ))) hx.symm hy.symm
    _ = degreeZero (L.zcomp (zero_add (0:ℤ)) x y) := L.comp_cls (zero_add (0:ℤ)) x y
    _ = _ := (congrArg degreeZero hprod).trans (originalHZero_degreeZero_zero31 L A C)

theorem originalHZero_literal_identZero_iso31 {A B : OriginalHZeroObj31 L} (e : A ≅ B)
    (h : L.ident A.val = 0) : L.ident B.val = 0 := by
  let f : L.Hom A.val B.val 0 := e.hom
  let g : L.Hom B.val A.val 0 := e.inv
  have hfg : L.comp (zero_add (0:ℤ)) f g = L.ident B.val := e.inv_hom_id
  have hf : f = 0 := by
    calc
      _ = L.comp (zero_add (0:ℤ)) f (L.ident A.val) := (Category.id_comp e.hom).symm
      _ = _ := by
        rw [h]
        exact originalHZero_literal_comp_zero31 L f
  refine hfg.symm.trans ?_
  rw [hf]
  exact originalHZero_literal_zero_comp31 L g

#print axioms originalHZero_literal_comp_zero31
#print axioms originalHZero_literal_zero_comp31
#print axioms originalHZero_literal_identZero_iso31
end HigherReconstruction.PointRecovery.Morita.Table
end
