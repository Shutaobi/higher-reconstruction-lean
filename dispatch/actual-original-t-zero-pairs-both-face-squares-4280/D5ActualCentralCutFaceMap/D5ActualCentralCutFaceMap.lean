import D5ActualCentralCutRingPushout

/-! An actual restriction descends with the same distinguished
parameter on source and target. Its readback is forced by the two
literal principal-ideal quotients. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits
universe u
variable {A B : Type u} [CommRing A] [CommRing B]

def actualCentralCutFaceMap (f : A →+* B) (a : A) (b : B) (h : f a = b) :
    ActualCentralCutRing a →+* ActualCentralCutRing b := by
  subst b
  exact actualCentralCutScalar f a

theorem actualCentralCutFaceMap_reads (f : A →+* B) (a : A) (b : B) (h : f a = b) (x : A) :
    actualCentralCutFaceMap f a b h (actualCentralCutMap a x) = actualCentralCutMap b (f x) := by
  subst b
  exact actualCentralCutScalar_reads f a x

theorem actualCentralCutFace_ring_pushout (f : A →+* B) (a : A) (b : B) (h : f a = b) :
    IsPushout (CommRingCat.ofHom (actualCentralCutMap a)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (actualCentralCutFaceMap f a b h)) (CommRingCat.ofHom (actualCentralCutMap b)) := by
  subst b
  exact actualCentralCut_ring_pushout f a

#print axioms actualCentralCutFaceMap_reads
#print axioms actualCentralCutFace_ring_pushout
end HigherReconstruction.D5ActualAffine
end
