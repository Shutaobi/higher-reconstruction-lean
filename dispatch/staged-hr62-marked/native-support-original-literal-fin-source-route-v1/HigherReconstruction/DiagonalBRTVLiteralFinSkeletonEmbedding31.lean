import HigherReconstruction.DiagonalBRTVLiteralFinSkeletonFullTable31
import HigherReconstruction.DiagonalEnhancementRoute

/-! The smaller object code is fully included in the original literal
table. At every pair of selected labels and every degree, the arrow
is exactly the identity of the original cochain. For the existing
Route universe, the lifted code still has the displayed genuine
equivalence to the original Type-v code. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A)

def literalFinSkeletonEmbedding31 (f : A) :
    (literalFinSkeletonFullCategory31 φ f).dg.Embedding (Z2.literal φ f).dg where
  obj := literalFiniteIndexSkeletonLabel31
  arrow := Table.identity _

def literalFinSkeletonLiftedCategory31 (f : A) : Category.{u,v,v+1} k :=
  ⟨ULift.{v+1} (LiteralFiniteIndexFactor31 A f),
    (Z2.literal φ f).dg.full (fun X => literalFiniteIndexSkeletonLabel31 X.down)⟩

def literalFinSkeletonLiftedObjCodeEquiv31 (f : A) :
    (literalFinSkeletonLiftedCategory31 φ f).Obj ≃ LiteralFiniteIndexFactor31 A f :=
  ⟨ULift.down,ULift.up,(fun X => by cases X; rfl),(fun _ => rfl)⟩

def literalFinSkeletonLiftedEmbedding31 (f : A) :
    (literalFinSkeletonLiftedCategory31 φ f).dg.Embedding (Z2.literal φ f).dg where
  obj X := literalFiniteIndexSkeletonLabel31 X.down
  arrow := Table.identity _

#print axioms literalFinSkeletonEmbedding31
#print axioms literalFinSkeletonLiftedObjCodeEquiv31
#print axioms literalFinSkeletonLiftedEmbedding31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
