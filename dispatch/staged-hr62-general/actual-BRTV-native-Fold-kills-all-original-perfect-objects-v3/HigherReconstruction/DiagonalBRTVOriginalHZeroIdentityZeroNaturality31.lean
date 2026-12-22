import HigherReconstruction.DiagonalBRTVOriginalHZeroIdentityZeroTransport31
import Mathlib.CategoryTheory.Whiskering

/-! The two independent transports of a zero identity can be applied
at already typed object handles, rather than one expanding concrete
composite isomorphism of two large H⁰ models. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w x y
variable {k : Type u} [Field k] {S : Type w} {C : Type x} [CategoryTheory.Category.{y} C]

theorem originalHZero_literal_identZero_of_natIsoApp31 (L : Table.{u,v,w} k S)
    {P Q : C ⥤ OriginalHZeroObj31 L} (η : P ≅ Q) (X : C)
    (hX : L.ident (Q.obj X).val = 0) : L.ident (P.obj X).val = 0 :=
  originalHZero_literal_identZero_iso31 L (η.app X).symm hX

theorem originalHZero_literal_identZero_of_mapIso31 (L : Table.{u,v,w} k S)
    (G : C ⥤ OriginalHZeroObj31 L) {X Y : C} (e : X ≅ Y)
    (hX : L.ident (G.obj X).val = 0) : L.ident (G.obj Y).val = 0 :=
  originalHZero_literal_identZero_iso31 L (G.mapIso e) hX

#print axioms originalHZero_literal_identZero_of_natIsoApp31
#print axioms originalHZero_literal_identZero_of_mapIso31
end HigherReconstruction.PointRecovery.Morita.Table
end
