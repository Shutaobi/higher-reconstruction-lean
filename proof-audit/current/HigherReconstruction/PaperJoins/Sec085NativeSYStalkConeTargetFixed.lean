import HigherReconstruction.PaperJoins.Sec085RepresentedTestReplaceConeVertex
import HigherReconstruction.PaperJoins.Sec085ActualSYNativeBoundedConeSplit
import HigherReconstruction.DiagonalBRTVNativeStalkSESConeProjection31
import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31
import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31
import HigherReconstruction.DiagonalBRTVNativeTestPeriodicTriangle21

/- The actual stalk SES in the canonical singular-Yoneda model, with BOTH
specified module maps. The quotient stalk is reached via the real
quasi-isomorphism of the literal cone; the target inclusion reads p, not
an unrelated choice of morphism with the same endpoints. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery.Morita BoundedCoh BoundedQuotient StalkBounded
open DiagonalTower (Chain Quasi)
open DiagonalClasses (cls_pick)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : Coh R}
variable (i : A.M →ₗ[R] B.M) (p : B.M →ₗ[R] C.M)
set_option autoImplicit false
set_option maxRecDepth 14500
set_option maxHeartbeats 2700000

local notation "T" => actualSYTable31 k (R:=R)
local notation "S" => actualSYReferenceSingularity31 k (R:=R)
local notation "P" => actualNativeTestPeriodicCat31 T

private theorem nativeSYChainExt85 {A B : BoundedCoh R}
    {f g : Chain A.cochain B.cochain} (e : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨f,hf⟩
  rcases g with ⟨g,hg⟩
  have h : f = g := funext e
  subst g
  rfl

def nativeSYStalkTargetIn85 : object B ⟶ ordinaryStalkCone31 i :=
  chainFromCycle (NativeCone31.targetIn (ordinary i).val (ordinary i).property)
    (NativeCone31.targetIn_closed (ordinary i).val (ordinary i).property)

theorem nativeSYStalkTargetIn_projection85 (h₀ : ∀ a, p (i a)=0) :
    nativeSYStalkTargetIn85 i ≫ ordinaryStalkConeProjection31 i p h₀ =
      StalkComplex.morphism p := by
  change Chain.comp (ordinaryStalkConeProjection31 i p h₀)
    (nativeSYStalkTargetIn85 i) = StalkComplex.morphism p
  apply nativeSYChainExt85
  intro n
  apply LinearMap.ext
  intro x
  change (ordinaryStalkConeProjection31 i p h₀).app n (x,0) =
    (StalkComplex.morphism p).app n x
  exact ordinaryStalkConeProjection_target31 i p h₀ n x

/-- The literal original cone test on the two stalks, with a typed third
object. Keeping this wrapper separate avoids repeatedly evaluating the
entire CW quotient while elaborating statement or proof. -/
def nativeSYStalkOriginalTest85 :
    (T).Test (object A) (object B) (ordinaryStalkCone31 i) :=
  nativeSYOriginalConeTest85 k (ordinary i).val (ordinary i).property

theorem nativeSYStalkOriginalTestRepresents85 :
    (nativeSYStalkOriginalTest85 k i).represents :=
  nativeSYOriginalConeRepresents85 k (ordinary i).val (ordinary i).property

theorem nativeSYStalkOriginalTestFirst85 :
    Table.degreeZero (nativeSYStalkOriginalTest85 k i).f =
      (S).coh.fromMap (M:=A) (N:=B) i := by
  change Table.degreeZero (nativeSYBoundedClosed85 k (ordinary i).val (ordinary i).property) =
    Table.degreeZero (actualSYCoherentCycle31 k i)
  apply congrArg Table.degreeZero
  apply Subtype.ext
  change nativeSYBoundedHomogeneous85 k 0 (ordinary i).val = (actualSYCoherentCycle31 k i).val
  rw [actualSYCoherentCycle_val31]
  rfl

theorem nativeSYStalkOriginalTargetClass85 :
    Table.degreeZero (nativeSYStalkOriginalTest85 k i).i =
      (actualSYReferenceFromBounded31 k (R:=R)).map (nativeSYStalkTargetIn85 i) := by
  rfl

#print axioms nativeSYStalkTargetIn_projection85
#print axioms nativeSYStalkOriginalTestFirst85
#print axioms nativeSYStalkOriginalTargetClass85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
