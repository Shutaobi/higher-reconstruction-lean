import HROriginalKMAffineTensorSpan

/-! Form an actual triple affine intersection from the two
actual affine pair intersections over their common first chart.
All three pair projections are fixed by their original legs. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
open HROriginalKMAffineTensorSpan
universe u

structure Diagram (X : Scheme.{u}) where
  A : CommRingCat.{u}
  B : CommRingCat.{u}
  D : CommRingCat.{u}
  AB : CommRingCat.{u}
  AD : CommRingCat.{u}
  BD : CommRingCat.{u}
  iA : Spec A ⟶ X
  iB : Spec B ⟶ X
  iD : Spec D ⟶ X
  abA : Spec AB ⟶ Spec A
  abB : Spec AB ⟶ Spec B
  adA : Spec AD ⟶ Spec A
  adD : Spec AD ⟶ Spec D
  bdB : Spec BD ⟶ Spec B
  bdD : Spec BD ⟶ Spec D
  pbAB : IsPullback abA abB iA iB
  pbAD : IsPullback adA adD iA iD
  pbBD : IsPullback bdB bdD iB iD

variable {X : Scheme.{u}} (T : Diagram X)

def Diagram.tripleRing : CommRingCat.{u} := (specTensorSpan T.abA T.adA).ring

def Diagram.toAB : Spec T.tripleRing ⟶ Spec T.AB := Spec.map (specTensorSpan T.abA T.adA).left
def Diagram.toAD : Spec T.tripleRing ⟶ Spec T.AD := Spec.map (specTensorSpan T.abA T.adA).right

theorem Diagram.triple_isPullback : IsPullback T.toAB T.toAD T.abA T.adA :=
  specTensorSpan_pullback T.abA T.adA

def Diagram.toA : Spec T.tripleRing ⟶ Spec T.A := T.toAB ≫ T.abA
def Diagram.toB : Spec T.tripleRing ⟶ Spec T.B := T.toAB ≫ T.abB
def Diagram.toD : Spec T.tripleRing ⟶ Spec T.D := T.toAD ≫ T.adD

theorem Diagram.triple_ab : T.toA ≫ T.iA = T.toB ≫ T.iB := by
  simp only [Diagram.toA,Diagram.toB,Category.assoc,T.pbAB.w]

theorem Diagram.triple_ad : T.toA ≫ T.iA = T.toD ≫ T.iD := by
  change (T.toAB ≫ T.abA) ≫ T.iA = (T.toAD ≫ T.adD) ≫ T.iD
  rw [T.triple_isPullback.w,Category.assoc,T.pbAD.w,← Category.assoc]

theorem Diagram.triple_bd : T.toB ≫ T.iB = T.toD ≫ T.iD :=
  T.triple_ab.symm.trans T.triple_ad

def Diagram.toBD : Spec T.tripleRing ⟶ Spec T.BD := T.pbBD.lift T.toB T.toD T.triple_bd

theorem Diagram.toBD_fst : T.toBD ≫ T.bdB = T.toB :=
  T.pbBD.lift_fst T.toB T.toD T.triple_bd

theorem Diagram.toBD_snd : T.toBD ≫ T.bdD = T.toD :=
  T.pbBD.lift_snd T.toB T.toD T.triple_bd

#print axioms Diagram.triple_isPullback
#print axioms Diagram.triple_ab
#print axioms Diagram.triple_ad
#print axioms Diagram.toBD_fst
#print axioms Diagram.toBD_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
