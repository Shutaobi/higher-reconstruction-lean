import HigherReconstruction.DiagonalBRTVIdentity

/-! Extract genuine homotopies from the two inverse equations on the
same original dg-table arrow representatives. No change of enhancement
or abstract replacement of the representatives is made. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cls cls_eq)
open DiagonalEnriched (boundary_at)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {A B : S}

theorem originalDegreeZeroInverseHomotopies31 (f : L.ZMap A B 0) (g : L.ZMap B A 0)
    (h₁ : L.comp (zero_add (0:ℤ)) (degreeZero g) (degreeZero f) = L.ident A)
    (h₂ : L.comp (zero_add (0:ℤ)) (degreeZero f) (degreeZero g) = L.ident B) :
    ∃ (a : (L.hom A A).X (-1)) (b : (L.hom B B).X (-1)),
      (L.hom A A).d (-1) a = (L.zcomp (zero_add (0:ℤ)) g f).val - L.id A ∧
      (L.hom B B).d (-1) b = (L.zcomp (zero_add (0:ℤ)) f g).val - L.id B := by
  let idA : L.ZMap A A 0 := ⟨L.id A, L.closed A⟩
  let idB : L.ZMap B B 0 := ⟨L.id B, L.closed B⟩
  let zA : L.ZMap A A 0 := L.zcomp (zero_add (0:ℤ)) g f
  let zB : L.ZMap B B 0 := L.zcomp (zero_add (0:ℤ)) f g
  have hA : cls (L.hom A A) 0 zA = cls (L.hom A A) 0 idA :=
    (L.comp_cls (zero_add (0:ℤ)) g f).symm.trans h₁
  have hB : cls (L.hom B B) 0 zB = cls (L.hom B B) 0 idB :=
    (L.comp_cls (zero_add (0:ℤ)) f g).symm.trans h₂
  obtain ⟨a,ha⟩ := (boundary_at (D:=L.hom A A) (n:=(-1:ℤ)) _).mp ((cls_eq zA idA).mp hA)
  obtain ⟨b,hb⟩ := (boundary_at (D:=L.hom B B) (n:=(-1:ℤ)) _).mp ((cls_eq zB idB).mp hB)
  exact ⟨a,b,ha,hb⟩

#print axioms originalDegreeZeroInverseHomotopies31
end HigherReconstruction.PointRecovery.Morita.Table
end
