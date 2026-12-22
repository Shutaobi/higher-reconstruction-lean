import HigherReconstruction.DiagonalBRTVIdentity

/-! A left and a right inverse of the same selected closed arrow in
the original dg table agree by an actual degree -1 boundary. It needs
the arrow itself, not just matching endpoint labels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cls cls_eq)
open DiagonalEnriched (boundary_at)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {A B : S}

theorem originalDegreeZeroInverseBoundary31
    (f : L.ZMap A B 0) (x y : L.ZMap B A 0)
    (hx : L.comp (zero_add (0:ℤ)) (degreeZero f) (degreeZero x) = L.ident B)
    (hy : L.comp (zero_add (0:ℤ)) (degreeZero y) (degreeZero f) = L.ident A) :
    ∃ a : (L.hom B A).X (-1), (L.hom B A).d (-1) a = x.val-y.val := by
  have he : degreeZero x = degreeZero y := calc
    _ = L.comp (zero_add (0:ℤ)) (L.ident A) (degreeZero x) := (unitH (degreeZero x)).1.symm
    _ = L.comp (zero_add (0:ℤ)) (L.comp (zero_add (0:ℤ)) (degreeZero y) (degreeZero f)) (degreeZero x) :=
      congrArg (fun w : L.Hom A A 0 => L.comp (zero_add (0:ℤ)) w (degreeZero x)) hy.symm
    _ = L.comp (zero_add (0:ℤ)) (degreeZero y) (L.comp (zero_add (0:ℤ)) (degreeZero f) (degreeZero x)) :=
      Karoubi.assoc (degreeZero y) (degreeZero f) (degreeZero x)
    _ = L.comp (zero_add (0:ℤ)) (degreeZero y) (L.ident B) :=
      congrArg (L.comp (zero_add (0:ℤ)) (degreeZero y)) hx
    _ = _ := (unitH (degreeZero y)).2
  change cls (L.hom B A) 0 x = cls (L.hom B A) 0 y at he
  exact (boundary_at (D:=L.hom B A) (n:=(-1:ℤ)) _).mp ((cls_eq x y).mp he)

#print axioms originalDegreeZeroInverseBoundary31
end HigherReconstruction.PointRecovery.Morita.Table
end
