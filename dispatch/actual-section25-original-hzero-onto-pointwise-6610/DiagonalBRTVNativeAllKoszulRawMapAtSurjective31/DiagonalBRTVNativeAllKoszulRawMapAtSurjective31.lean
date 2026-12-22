import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawMapAtHits31
import HigherReconstruction.DiagonalBRTVOriginalHZeroMapSurjOfPointwise31

/-! Reuse the verified pointwise representatives of the exact raw class
map. Infer the concrete functor-map surjectivity result from the abstract
fixed-carrier theorem rather than elaborating it as a new theorem head. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

def nativeAllKoszulRawHZero_map_surjective31 {A B : KoszulBounded31 F} :=
  Table.originalHZeroMap_surjective_of_pointwise31
    (L:=actualKoszulCohsTable31 F) (nativeAllKoszulFullRawHZero31 F)
    (A:=A) (B:=B) (nativeAllKoszulRawMapAt31 (A:=A) (B:=B))
    (fun _ => rfl)
    (fun x => nativeAllKoszulRawMapAt_hits31 (A:=A) (B:=B) x)

#print axioms nativeAllKoszulRawHZero_map_surjective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
