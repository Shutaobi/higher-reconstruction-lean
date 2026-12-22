import HigherReconstruction.DiagonalBRTVNativeKoszulFoldPerfectMarkerZero31
import HigherReconstruction.DiagonalBRTVExactDrinfeldFreeModel31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulProjectiveIngress31

/-! The common all-bounded strict K comparison quotient uses the
same derived perfect classes as on the R side. On the original
finite projective labels its predicate is literally the Q₂ marker.
The only new quotient datum is the named Drinfeld free construction
on this fixed table and full subcategory. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700

def nativeAllKoszulPerfectLabel31 (A : KoszulBounded31 F) : Prop :=
  ∃ X : FirstDerived R, FirstDerivedPerfect31 X ∧
    Nonempty ((nativeKoszulDerived31 s).obj X ≅ (q31 F).obj A)

theorem nativeAllKoszulPerfectLabel_of_restriction31 (A : BoundedCoh R)
    (h : nativePerfectK31 R A) : nativeAllKoszulPerfectLabel31 s (nativeKoszulObj31 s A) :=
  ⟨(qAc R).obj A,h,⟨Iso.refl _⟩⟩

theorem nativeAllKoszulPerfectLabel_of_projectiveLabel31
    (A : actualKoszulFiniteProjectiveObj31 F) :
    nativeAllKoszulPerfectLabel31 s A.val ↔ nativeKoszulPerfectProjectiveLabel31 s A :=
  Iff.rfl

theorem nativeAllKoszulPerfectLabel_iso31
    {A B : KoszulBounded31 F} (e : (q31 F).obj A ≅ (q31 F).obj B) :
    nativeAllKoszulPerfectLabel31 s A ↔ nativeAllKoszulPerfectLabel31 s B := by
  constructor
  · rintro ⟨X,hX,⟨i⟩⟩
    exact ⟨X,hX,⟨i ≪≫ e⟩⟩
  · rintro ⟨X,hX,⟨i⟩⟩
    exact ⟨X,hX,⟨i ≪≫ e.symm⟩⟩

abbrev NativeAllKoszulPerfectFree31 :=
  Table.ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1}
    (liftTable (actualKoszulCohsTable31 F)) (nativeAllKoszulPerfectLabel31 s)

#print axioms nativeAllKoszulPerfectLabel_of_restriction31
#print axioms nativeAllKoszulPerfectLabel_of_projectiveLabel31
#print axioms nativeAllKoszulPerfectLabel_iso31
#print axioms NativeAllKoszulPerfectFree31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
