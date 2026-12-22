import HigherReconstruction.DiagonalBRTVAdmitShift

/-! Two strict graded cycle matrices with both true unit products
represent a shift in the identical Table. Separate this abstract class
passage from the original concrete matrix proofs. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w}

structure ShiftCycleMatrix31 (T : Table.{u,v,w} k S) (Y X : S) (n : ℤ) where
  out : T.ZMap Y X n
  back : T.ZMap X Y (-n)
  left : T.m (neg_add_cancel n) back.val out.val = T.id Y
  right : T.m (add_neg_cancel n) out.val back.val = T.id X

theorem ShiftCycleMatrix31.hasShift {T : Table.{u,v,w} k S} {Y X : S} {n : ℤ}
    (D : ShiftCycleMatrix31 T Y X n) : T.Shift Y X n :=
  ⟨cls (T.hom Y X) n D.out,cls (T.hom X Y) (-n) D.back,
    (T.comp_cls (neg_add_cancel n) D.back D.out).trans
      (congrArg (cls (T.hom Y Y) 0) (Subtype.ext D.left)),
    (T.comp_cls (add_neg_cancel n) D.out D.back).trans
      (congrArg (cls (T.hom X X) 0) (Subtype.ext D.right))⟩

#print axioms ShiftCycleMatrix31.hasShift
end HigherReconstruction.PointRecovery.Morita.Table
end
