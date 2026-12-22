import HigherReconstruction.DiagonalBRTVOriginalStrictHZeroReadbackArrowSquare31

/-! Keep the four arrows and the closed product equality in one typed
record. The ordinary comparison is given by taking classes of the
same four projections, with no recompilation of the product proof. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31 (actualArrowSquare31)
universe u v w
variable {k : Type u} [Field k] {X : Type w} (L : Table.{u,v,w} k X)

structure OriginalClosedProductSquare31 (A B C D : X) where
  top : L.ZMap A B 0
  bottom : L.ZMap C D 0
  left : L.ZMap A C 0
  right : L.ZMap B D 0
  closedComm : L.zcomp (zero_add (0:ℤ)) right top = L.zcomp (zero_add (0:ℤ)) bottom left

variable {L} {A B C D : X}

theorem OriginalClosedProductSquare31.hZeroSquare31 (e : OriginalClosedProductSquare31 L A B C D) :
    actualArrowSquare31 (D:=OriginalHZeroObj31 L) (degreeZero e.top) (degreeZero e.left)
      (degreeZero e.right) (degreeZero e.bottom) :=
  originalHZero_arrowSquare_of_zcomp31 L e.top e.bottom e.left e.right e.closedComm

theorem OriginalClosedProductSquare31.hZeroSquareWithIso31 (e : OriginalClosedProductSquare31 L A B C D)
    (i : (⟨A⟩ : OriginalHZeroObj31 L) ≅ ⟨C⟩) (j : (⟨B⟩ : OriginalHZeroObj31 L) ≅ ⟨D⟩)
    (hi : i.hom = degreeZero e.left) (hj : j.hom = degreeZero e.right) :
    actualArrowSquare31 (D:=OriginalHZeroObj31 L) (degreeZero e.top) i.hom j.hom (degreeZero e.bottom) :=
  hi.symm ▸ hj.symm ▸ e.hZeroSquare31

#print axioms OriginalClosedProductSquare31.hZeroSquare31
#print axioms OriginalClosedProductSquare31.hZeroSquareWithIso31
end HigherReconstruction.PointRecovery.Morita.Table
end
