import HigherReconstruction.DiagonalBRTVStrictClosedLiftHZeroDirectCone31
import HigherReconstruction.DiagonalBRTVExactDrinfeldIngressSplitInvert31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! The exact Drinfeld epsilon inverts the chosen original direct
strict arrow with the given actual strong acyclic cone; there is
no localization clause in this proof. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w a b t
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {Acy : S → Prop}
variable {C : Type a} [CategoryTheory.Category.{b} C]
variable (Q : Table.ExactDrinfeldFreeModel31.{u,v+1,w,t} (liftTable L) Acy) (o : C → S)
variable (r : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (o X) (o Y) 0)
variable (h0 : ∀ X : C, r (𝟙 X) = ⟨L.id (o X),L.closed (o X)⟩)
variable (h1 : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
  r (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (r g) (r f))
variable {X Y : C} {Z : S} (f : X ⟶ Y) (c : L.Test (o X) (o Y) Z)

theorem exactDrinfeldStrictClosedDirectIsIso31 (e : c.f = r f) (d : Table.SplitConeMatrix31 c) (hZ : Acy Z) :
    IsIso ((strictClosedLiftHZeroDirect31 Q.ingress o r h0 h1).map f) := by
  apply (Table.originalHZero_isIso_iff31 Q.dg _).mpr
  exact (strictClosedLiftHZeroDirect_testClass31 Q.ingress o r h0 h1 f c e).symm ▸
    Q.ingressClassInvertibleOfSplit31 (upTest31 c) (upSplitCone31 d) hZ

#print axioms exactDrinfeldStrictClosedDirectIsIso31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
