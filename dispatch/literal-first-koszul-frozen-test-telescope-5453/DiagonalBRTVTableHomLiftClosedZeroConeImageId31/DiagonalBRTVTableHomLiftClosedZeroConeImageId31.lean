import HigherReconstruction.DiagonalBRTVTableHomLiftClosedZeroConeImageDatum31

/-! Freeze the dependent test telescope before specializing the datum.
The identity-label constructor elaborates its dependent fields only on
an abstract table and an abstract source category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v
variable {k : Type u} [Field k] {S : Type (u+1)} [CategoryTheory.Category.{v} S]

def StrictClosedZeroConeIdTest31 (L : Table.{u,u,u+1} k S) (Mark : S → Prop)
    (z : ∀ {A B : S}, (A ⟶ B) → L.ZMap A B 0) (W : MorphismProperty S) : Prop :=
  ∀ {A B : S} (g : A ⟶ B),
    (∃ Z : S, (liftTable L).ConeOverClass31
      (liftHZeroEquiv31 L A B (Table.degreeZero (z g))) Z ∧ Mark Z) ↔ W g

def strictClosedZeroConeImageDatumId31
    (L : Table.{u,u,u+1} k S) (Mark : S → Prop)
    (z : ∀ {A B : S}, (A ⟶ B) → L.ZMap A B 0)
    (hi : ∀ A : S, z (𝟙 A) = ⟨L.id A,L.closed A⟩)
    (hc : ∀ {A B D : S} (f : A ⟶ B) (g : B ⟶ D),
      z (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (z g) (z f))
    (W : MorphismProperty S) (h : StrictClosedZeroConeIdTest31 L Mark z W) :
    StrictClosedZeroConeImageDatum31 S L Mark :=
  ⟨id,z,hi,hc,W,h⟩

#print axioms StrictClosedZeroConeIdTest31
#print axioms strictClosedZeroConeImageDatumId31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
