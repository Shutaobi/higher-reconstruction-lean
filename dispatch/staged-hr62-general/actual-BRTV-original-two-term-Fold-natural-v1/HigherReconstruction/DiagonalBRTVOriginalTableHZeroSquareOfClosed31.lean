import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Exact closed zero squares give naturality in the same ordinary
quotient. Typed before any specialization to a large dg table. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {O : Type w}

theorem originalHZero_square_of_zcomp31 (T : Table.{u,v,w} k O)
    {A B C D : O} (f : T.ZMap A B 0) (g : T.ZMap C D 0)
    (i : T.ZMap A C 0) (j : T.ZMap B D 0)
    (h : T.zcomp (zero_add (0:ℤ)) j f = T.zcomp (zero_add (0:ℤ)) g i) :
    (show (⟨A⟩ : OriginalHZeroObj31 T) ⟶ ⟨B⟩ from degreeZero f) ≫
      (show (⟨B⟩ : OriginalHZeroObj31 T) ⟶ ⟨D⟩ from degreeZero j) =
    (show (⟨A⟩ : OriginalHZeroObj31 T) ⟶ ⟨C⟩ from degreeZero i) ≫
      (show (⟨C⟩ : OriginalHZeroObj31 T) ⟶ ⟨D⟩ from degreeZero g) :=
  (T.comp_cls (zero_add (0:ℤ)) j f).trans
    ((congrArg (fun z : T.ZMap A D 0 => degreeZero z) h).trans (T.comp_cls (zero_add (0:ℤ)) g i).symm)

#print axioms originalHZero_square_of_zcomp31
end HigherReconstruction.PointRecovery.Morita.Table
end
