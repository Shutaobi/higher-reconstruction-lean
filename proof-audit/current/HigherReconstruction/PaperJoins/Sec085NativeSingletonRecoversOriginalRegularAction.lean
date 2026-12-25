import HigherReconstruction.PaperJoins.Sec085NativeKellerRegularLiftWithoutPointDictionary
import HigherReconstruction.PaperJoins.Sec085GradedLinearFamilyStrictAssembly
import HigherReconstruction.DiagonalBRTVTableHomLiftDownChain31

/-! Recover the actual point and the strict total algebra hom directly
from the chosen native one-object inclusion. The round trip is equality
of the original strict functor, not just an H⁰ or H* comparison. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive.COS HHBarMap.DGSide Periodic PointRecovery.Morita CategoryTheory
open DiagonalTower (Chain)
open TableHomLift31 (downChain31 componentEquiv)
set_option autoImplicit false
set_option maxRecDepth 9200
set_option maxHeartbeats 950000
variable {k : Type} [Field k] {D : AlgebraDG k} {Y : Periodic.Cat.World.{0,1} k}
  (j : nativeOriginalLiftedSingleton85 D ⟶ nativeOriginalLiftedWorld85 Y)

def actualNativeRegularArrowAtPointChain85 :
    Chain ((DGRight.indexed D).c)
      (Y.B.chain.table.hom (j.obj PUnit.unit) (j.obj PUnit.unit)) :=
  downChain31 (j.strict.map PUnit.unit PUnit.unit)

def actualNativeRegularArrowAtPointFamily85 :
    NativeGradeFamily85 D (Y.B.endDG (j.obj PUnit.unit)) where
  part n := ((Y.B.endDG (j.obj PUnit.unit)).W n).subtype.comp
    ((actualNativeRegularArrowAtPointChain85 j).app n)
  grade n x := ((actualNativeRegularArrowAtPointChain85 j).app n x).property
  one := congrArg (fun z : ((nativeOriginalLiftedWorld85 Y).dg.hom (j.obj PUnit.unit) (j.obj PUnit.unit)).X 0 => z.down.val) (j.strict.unit PUnit.unit)
  mul i l x y := congrArg (fun z : ((nativeOriginalLiftedWorld85 Y).dg.hom (j.obj PUnit.unit) (j.obj PUnit.unit)).X (i+l) => z.down.val)
    (j.strict.comp (a:=PUnit.unit) (b:=PUnit.unit) (c:=PUnit.unit)
      (rfl : i+l=i+l) (ULift.up x) (ULift.up y))
  chain i x := congrArg Subtype.val (((actualNativeRegularArrowAtPointChain85 j).comm i x).symm)

def actualMarkedActionRecoveredFromNativeRegularArrow85 : KellerOneObjectAction85 D Y :=
  ⟨j.obj PUnit.unit,(actualNativeRegularArrowAtPointFamily85 j).strict⟩

theorem actualNativeRegularArrowHasExactlyTheseCoefficients85 (n : ℤ) (x : D.W n) :
    (actualMarkedActionRecoveredFromNativeRegularArrow85 j).act.alg x.val =
      ((actualNativeRegularArrowAtPointChain85 j).app n x).val :=
  (actualNativeRegularArrowAtPointFamily85 j).strict_onGrade n x

private theorem actualNativeRegularDegreeChainExt85
    {A B : DiagonalTower.Cochain.{0,1} k} (a b : Chain A B) (h : a.app = b.app) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem actualStrictNativeSingletonMapExt85
    (a b : nativeOriginalLiftedSingleton85 D ⟶ nativeOriginalLiftedWorld85 Y)
    (point : a.obj PUnit.unit = b.obj PUnit.unit)
    (hh : ∀ (n : ℤ) (x : ((nativeOriginalLiftedSingleton85 D).dg.hom PUnit.unit PUnit.unit).X n),
      HEq ((a.strict.map PUnit.unit PUnit.unit).app n x) ((b.strict.map PUnit.unit PUnit.unit).app n x)) :
    a = b := by
  rcases a with ⟨f,s⟩
  rcases b with ⟨g,t⟩
  have hfg : f = g := by
    funext x
    cases x
    exact point
  cases hfg
  have hm : s.map = t.map := by
    funext X Z
    cases X
    cases Z
    have eqcomp : (s.map PUnit.unit PUnit.unit).app = (t.map PUnit.unit PUnit.unit).app := by
      funext n
      apply LinearMap.ext
      intro x
      exact eq_of_heq (hh n x)
    exact actualNativeRegularDegreeChainExt85 _ _ eqcomp
  cases s
  cases t
  cases hm
  rfl

theorem actualNativeRegularArrowIsLiteralReembeddingOfRecoveredAction85 :
    nativeLiftedMarkedBoothAction85 (actualMarkedActionRecoveredFromNativeRegularArrow85 j) = j := by
  refine actualStrictNativeSingletonMapExt85
    (nativeLiftedMarkedBoothAction85 (actualMarkedActionRecoveredFromNativeRegularArrow85 j)) j rfl ?_
  intro n x
  apply heq_of_eq
  exact congrArg ULift.up (Subtype.ext (actualNativeRegularArrowHasExactlyTheseCoefficients85 j n x.down))

#print axioms actualNativeRegularArrowAtPointFamily85
#print axioms actualNativeRegularArrowHasExactlyTheseCoefficients85
#print axioms actualNativeRegularArrowIsLiteralReembeddingOfRecoveredAction85
end HigherReconstruction.PeifferBar.Adjoined
end