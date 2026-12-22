import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31
import HigherReconstruction.DiagonalBRTVSYStalkSelectedFirstLocalization

/-! Restrict the exact R-native bounded complexes and maps along K(P,F)→R.
This creates an actual map of derived localizations; it does not pretend
that every strict K-module is already an R-native stalk or assert equivalence. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxHeartbeats 800000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def nativeKoszulObj31 (A : BoundedCoh R) : KoszulBounded31 F :=
  ⟨restrictNativeBounded31 s A,restrictNativeKoszulAction31 s A⟩

def nativeKoszulHom31 {A B : BoundedCoh R} (f : A ⟶ B) :
    nativeKoszulObj31 s A ⟶ nativeKoszulObj31 s B :=
  ⟨restrictNativeChain31 s f,by
    intro i z
    change (restrictNativeChain31 s f).app (target i (-1)) 0 = 0
    exact map_zero _⟩

def nativeKoszulFunctor31 : BoundedCoh R ⥤ KoszulBounded31 F where
  obj := nativeKoszulObj31 s
  map f := nativeKoszulHom31 s f
  map_id _ := KoszulBounded31.hom_ext31 fun _ _ => rfl
  map_comp _ _ := KoszulBounded31.hom_ext31 fun _ _ => rfl

theorem nativeKoszulFunctor_quasi_iff31 {A B : BoundedCoh R} (f : A ⟶ B) :
    KoszulBounded31.quasi31 F ((nativeKoszulFunctor31 s).map f) ↔ quasiIso R f :=
  restrictNativeChain_quasi_iff31 s f

theorem nativeKoszulDerived_inverts31 :
    (quasiIso R).IsInvertedBy (nativeKoszulFunctor31 s ⋙ KoszulBounded31.q31 F) := by
  intro A B f hf
  exact KoszulBounded31.q31_inverts ((nativeKoszulFunctor31 s).map f)
    ((nativeKoszulFunctor_quasi_iff31 s f).2 hf)

def nativeKoszulDerived31 : FirstDerived R ⥤ KoszulBounded31.derived31 F :=
  qAcLift (nativeKoszulFunctor31 s ⋙ KoszulBounded31.q31 F) (nativeKoszulDerived_inverts31 s)

theorem nativeKoszulDerived_map31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (nativeKoszulDerived31 s).map ((qAc R).map f) =
      (KoszulBounded31.q31 F).map (nativeKoszulHom31 s f) :=
  qAc_lift_map (nativeKoszulFunctor31 s ⋙ KoszulBounded31.q31 F)
    (nativeKoszulDerived_inverts31 s) f

#print axioms nativeKoszulFunctor31
#print axioms nativeKoszulFunctor_quasi_iff31
#print axioms nativeKoszulDerived_inverts31
#print axioms nativeKoszulDerived_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
