import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordCarrierRead31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftQuotientPre31

/-! Exact named input from Drinfeld, *DG quotients of DG categories*,
arXiv:math/0210114v7, §2.4 and Theorem 3.4 for the quotient of §3.1–3.2.
This is a statement of the published result on genuinely literal models,
not an axiom or a proof that a specific abstract free-model record qualifies.

Over the field k the required Hom complexes are homotopically flat.
The two actual pretriangulated hypotheses identify A^tr and B^tr with
the two original H⁰ categories. Drinfeld's named comparison is induced
by the same ingress; its source Verdier quotient has the original
object labels. Hence the fully faithful singleton inclusion
H⁰(A/B) → (A/B)^tr is essentially surjective. The localization class is
exactly the morphisms with a cone represented by an object of the
marked full subcategory. This corollary introduces no arbitrary Φ. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}

def drinfeld34RepresentedConeFamily31 (L : Table.{u,u+1,u+1} k X) (B : X → Prop) :
    MorphismProperty (OriginalHZeroObj31 L) :=
  fun A C f => ∃ Z : X, L.ConeOverClass31 (show L.Hom A.val C.val 0 from f) Z ∧ B Z

def drinfeld34LiteralHZeroIngress31 {L : Table.{u,u+1,u+1} k X} {B : X → Prop}
    (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L B) :
    OriginalHZeroObj31 L ⥤ OriginalHZeroObj31 Q.dg :=
  closedHZeroReadbackFunctor31 Q.ingress.toCohsDgReadback31.toClosedHZeroReadback31

def Drinfeld34PublishedLiteralPretriangulated31 (k : Type u) [Field k] : Prop :=
  ∀ {X : Type (u+1)} (L : Table.{u,u+1,u+1} k X) (B : X → Prop)
    (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L B),
    Q.ActualLiteralCarrierRead31 →
    L.Pretriangulated →
    (L.full (fun A : Subtype B => A.val)).Pretriangulated →
      (drinfeld34LiteralHZeroIngress31 Q).IsLocalization (drinfeld34RepresentedConeFamily31 L B)

#print axioms drinfeld34RepresentedConeFamily31
#print axioms drinfeld34LiteralHZeroIngress31
#print axioms Drinfeld34PublishedLiteralPretriangulated31
end HigherReconstruction.PointRecovery.Morita.Table
end
