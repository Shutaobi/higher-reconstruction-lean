import HigherReconstruction.DiagonalBRTVLiteralFiniteIndexSkeleton31
import HigherReconstruction.DiagonalEnhancementFull

/-! The finite-index codes form an actually small-object full table.
All its morphism cochains and operations are the same original literal
ones on those labels. The exact essential-surjectivity witness is
separate. This says nothing about a small target comparison or τ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A)

def literalFinSkeletonFullCategory31 (f : A) : Category.{u,v,v} k :=
  ⟨LiteralFiniteIndexFactor31 A f,(Z2.literal φ f).dg.full literalFiniteIndexSkeletonLabel31⟩

theorem literalFinSkeletonFullCategory_hom31 {f : A} (X Y : LiteralFiniteIndexFactor31 A f) :
    (literalFinSkeletonFullCategory31 φ f).dg.hom X Y =
      (Z2.literal φ f).dg.hom (literalFiniteIndexSkeletonLabel31 X) (literalFiniteIndexSkeletonLabel31 Y) :=
  rfl

#print axioms literalFinSkeletonFullCategory31
#print axioms literalFinSkeletonFullCategory_hom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
