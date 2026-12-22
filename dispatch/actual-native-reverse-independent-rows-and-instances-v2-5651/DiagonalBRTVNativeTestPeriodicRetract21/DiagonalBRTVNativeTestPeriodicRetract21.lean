import HigherReconstruction.DiagonalBRTVActualOriginalPeriodicNativeTest31
import HigherReconstruction.HHPeriodTakahashi
import HigherReconstruction.DiagonalBRTVHull

/-! The retract appearing in the literal dg hull and the one in the
original native periodic H* category are the same signed retract. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)
local notation "C₀" => actualNativeTestPeriodicCat31 T
local notation "gr" => actualNativeTestPeriodicGrade31 T

theorem nativeTestPeriodicGrSplit21 (X Y : S) (n : ℤ) :
    T.GrSplit X Y n ↔
      ∃ a ∈ (C₀).W X Y n, ∃ b ∈ (C₀).W Y X (-n), (C₀).mul a b = (C₀).one X := by
  have hi : (gr X X 0 (T.ident X)).val = (C₀).one X :=
    actualTablePeriodicHGradeEquiv_one_val31 T (actualNativeTestHGradedDist31 T) X
  have hm (a : T.Hom X Y n) (b : T.Hom Y X (-n)) :
      (C₀).mul (gr X Y n a).val (gr Y X (-n) b).val =
        (gr X X 0 (T.comp (neg_add_cancel n) b a)).val :=
    actualTableRawSumMul_at_to31 (actualTableHOnly31 T) (neg_add_cancel n) b a
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨_,(gr X Y n a).property,_,(gr Y X (-n) b).property,(hm a b).trans ?_⟩
    exact (congrArg (fun x => (gr X X 0 x).val) h).trans hi
  · rintro ⟨a,ha,b,hb,h⟩
    obtain ⟨x,hx⟩ := (gr X Y n).surjective ⟨a,ha⟩
    obtain ⟨y,hy⟩ := (gr Y X (-n)).surjective ⟨b,hb⟩
    refine ⟨x,y,(gr X X 0).injective (Subtype.ext ?_)⟩
    exact (hm x y).symm.trans ((congrArg₂ (C₀).mul
      (congrArg Subtype.val hx) (congrArg Subtype.val hy)).trans (h.trans hi.symm))

#print axioms nativeTestPeriodicGrSplit21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
