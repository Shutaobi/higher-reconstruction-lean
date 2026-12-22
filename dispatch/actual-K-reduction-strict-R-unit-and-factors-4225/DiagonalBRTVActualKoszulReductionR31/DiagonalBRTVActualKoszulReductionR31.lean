import HigherReconstruction.DiagonalBRTVActualFibreAnnihilatedLinear31
import HigherReconstruction.DiagonalBRTVActualKoszulReductionP31
import HigherReconstruction.DiagonalBRTVNativeKoszulDerivedFunctor31

/-! Strict bounded base change along the actual original coefficient
augmentation K(P,F) → R. The result is the precise ε/F quotient
with the previous differential, and the comparison into restriction
is the genuine termwise onto unit. It need not be a quasi in general. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

def nativeKoszulReductionCochainR31 (A : KoszulBounded31 F) : Cochain.{u,u} R where
  X := nativeKoszulReductionTerm31 A
  module i := nativeFibreAnnihilatedModule31 s (nativeKoszulReductionP_Fzero31 A i)
  d i := nativeFibreAnnihilatedLinearMap31 s (nativeKoszulReductionP_Fzero31 A i)
    (nativeKoszulReductionP_Fzero31 A (i+1)) ((nativeKoszulReductionP31 A).d i)
  dd i x := (nativeKoszulReductionP31 A).dd i x

def nativeKoszulReductionBoundedR31 (A : KoszulBounded31 F) : BoundedCoh R where
  cochain := nativeKoszulReductionCochainR31 s A
  lower := A.base.lower
  upper := A.base.upper
  outside i h := (nativeKoszulReductionBoundedP31 A).outside i h
  finiteTerm i := by
    letI : Module.Finite (P k I) (A.base.cochain.X i) := A.base.finiteTerm i
    letI : Module.Finite (P k I) (nativeKoszulReductionTerm31 A i) :=
      Module.Finite.of_surjective (nativeKoszulReductionRel31 A i).mkQ
        (nativeKoszulReductionRel31 A i).mkQ_surjective
    exact nativeFibreAnnihilatedFinite31 s (M:=nativeKoszulReductionTerm31 A i)
      (nativeKoszulReductionP_Fzero31 A i)

def nativeKoszulReductionMapR31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    nativeKoszulReductionBoundedR31 s A ⟶ nativeKoszulReductionBoundedR31 s B :=
  ⟨fun i => nativeFibreAnnihilatedLinearMap31 s (nativeKoszulReductionP_Fzero31 A i)
     (nativeKoszulReductionP_Fzero31 B i) ((nativeKoszulReductionMapP31 f).app i),
    fun i x => (nativeKoszulReductionMapP31 f).comm i x⟩

def nativeKoszulReductionUnit31 (A : KoszulBounded31 F) :
    A ⟶ nativeKoszulObj31 s (nativeKoszulReductionBoundedR31 s A) :=
  ⟨{app := fun i => nativeFibreAnnihilatedIn31 s (nativeKoszulReductionP_Fzero31 A i)
       ((nativeKoszulReductionProjectionP31 A).app i)
    comm := fun i x => (nativeKoszulReductionProjectionP31 A).comm i x},
    fun i x => nativeKoszulReductionP_hzero31 A i x⟩

theorem nativeKoszulReductionUnit_surj31 (A : KoszulBounded31 F) (i : ℤ) :
    Function.Surjective ((nativeKoszulReductionUnit31 s A).val.app i) :=
  nativeKoszulReductionProjectionP_surj31 A i

theorem nativeKoszulReductionUnit_naturality31 {A B : KoszulBounded31 F} (f : A ⟶ B) :
    f ≫ nativeKoszulReductionUnit31 s B =
      nativeKoszulReductionUnit31 s A ≫ nativeKoszulHom31 s (nativeKoszulReductionMapR31 s f) := by
  apply hom_ext31
  intro i x
  rfl

#print axioms nativeKoszulReductionBoundedR31
#print axioms nativeKoszulReductionMapR31
#print axioms nativeKoszulReductionUnit_surj31
#print axioms nativeKoszulReductionUnit_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
