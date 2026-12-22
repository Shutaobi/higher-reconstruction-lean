import HigherReconstruction.DiagonalBRTVNativeSizedRightSingletonYoneda31
import HigherReconstruction.DiagonalBRTVNativeRightFullHZeroIncl31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroComp31

/-! The literal singleton map into an actual family of right modules.
Fullness and faithfulness follow from the true graded Yoneda row, not
from essential surjectivity or a Verdier localization. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory DiagonalRight NativeSizedDGRight31
open DiagonalClasses (onH_bij)
universe u t
variable {k : Type u} [Field k] {S : Type (u+1)} {T : Type t}
variable {L : Table.{u,u+1,u+1} k S}
variable (real : T → ModuleR (singletonRightSource31 L)) (i : S → T)
variable (eqs : ∀ A, real (i A) = singletonRightRep31 L A)

def nativeRightFullSingletonArrow31 : L.Arrow ((NativeRightLiteralTable31 real).full i) := by
  let A := sizedRightAllTable31 (singletonRightSource31 L)
  have e : (NativeRightLiteralTable31 real).full i = A.full (singletonRightRep31 L) :=
    (full_comp A real i).trans (congrArg (fun lab : S → ModuleR (singletonRightSource31 L) => A.full lab) (funext eqs))
  exact Eq.mp (congrArg (fun B : Table.{u,u+1,u+1} k S => L.Arrow B) e.symm)
    (sizedRightSingletonYoneda31 L).arrow

def nativeRightFullSingletonRead31 : ClosedHZeroReadback31 L (NativeRightLiteralTable31 real) :=
  ⟨i,(nativeRightFullSingletonArrow31 real i eqs).f,(nativeRightFullSingletonArrow31 real i eqs).one,
    fun {_ _ _} f g => (nativeRightFullSingletonArrow31 real i eqs).mul (zero_add (0:ℤ)) f.val g.val⟩

abbrev nativeRightFullSingletonHZero31 :
    OriginalHZeroObj31 L ⥤ OriginalHZeroObj31 (NativeRightLiteralTable31 real) :=
  closedHZeroReadbackFunctor31 (nativeRightFullSingletonRead31 real i eqs)

instance nativeRightFullSingletonHZero_full31 : (nativeRightFullSingletonHZero31 real i eqs).Full where
  map_surjective {A B} :=
    (onH_bij _ ((nativeRightFullSingletonArrow31 real i eqs).quasi A.val B.val) 0).2

instance nativeRightFullSingletonHZero_faithful31 : (nativeRightFullSingletonHZero31 real i eqs).Faithful where
  map_injective {A B} :=
    (onH_bij _ ((nativeRightFullSingletonArrow31 real i eqs).quasi A.val B.val) 0).1

#print axioms nativeRightFullSingletonArrow31
#print axioms nativeRightFullSingletonHZero31
#print axioms nativeRightFullSingletonHZero_full31
#print axioms nativeRightFullSingletonHZero_faithful31
end HigherReconstruction.PointRecovery.Morita.Table
end
