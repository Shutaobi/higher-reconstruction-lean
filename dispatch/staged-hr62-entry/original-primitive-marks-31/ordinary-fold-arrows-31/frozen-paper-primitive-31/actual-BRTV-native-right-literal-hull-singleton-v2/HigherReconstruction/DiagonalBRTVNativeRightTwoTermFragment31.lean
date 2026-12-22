import HigherReconstruction.DiagonalBRTVNativeRightFullSingletonHZero31
import HigherReconstruction.DiagonalBRTVNativeSingletonRightCone31

/-! Native unshifted singleton and literal two-term cone labels.
This is only the exact fragment used in the original cone
denominator test, not a substitute for the full pretr hull. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory DiagonalRight
universe u
variable {k : Type u} [Field k] {S : Type (u+1)}

inductive NativeLiteralRightTwoTermLabel31 (L : Table.{u,u+1,u+1} k S) : Type (u+1) where
  | singleton (A : S)
  | cone {A B : S} (f : L.ZMap A B 0)

def nativeLiteralRightTwoTermReal31 (L : Table.{u,u+1,u+1} k S) :
    NativeLiteralRightTwoTermLabel31 L → ModuleR (singletonRightSource31 L)
  | .singleton A => singletonRightRep31 L A
  | .cone f => singletonRightCone31 f

abbrev NativeRightTwoTermTable31 (L : Table.{u,u+1,u+1} k S) :=
  NativeRightLiteralTable31 (nativeLiteralRightTwoTermReal31 L)

abbrev nativeRightTwoTermSingleton31 (L : Table.{u,u+1,u+1} k S) :
    OriginalHZeroObj31 L ⥤ OriginalHZeroObj31 (NativeRightTwoTermTable31 L) :=
  nativeRightFullSingletonHZero31 (nativeLiteralRightTwoTermReal31 L)
    NativeLiteralRightTwoTermLabel31.singleton (fun _ => rfl)

#print axioms nativeLiteralRightTwoTermReal31
#print axioms nativeRightTwoTermSingleton31
end HigherReconstruction.PointRecovery.Morita.Table
end
