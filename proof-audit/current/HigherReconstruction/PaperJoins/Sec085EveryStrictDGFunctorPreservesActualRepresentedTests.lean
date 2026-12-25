import HigherReconstruction.PaperJoins.Sec085ActualTwoCellEndpointIdentitiesOnAllTargets

/- Every weakly represented Test is *absolutely* preserved by a strict
dg functor. No arbitrary target test object is assumed to be in the
image of the functor: the two generator homotopies are extended by
the actual target right action on Hom(W,−). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTower DiagonalTriangle DiagonalWeights DiagonalClasses
universe u v w w'
variable {k : Type u} [Field k] {O : Type w} {S : Table.{u,v,w} k O}
  {X Y Z W : O} (s : S.Test X Y Z) (r : NativeTwoCellConeHomotopies85 s)
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 950000

def actualTwoCellLeftHomotopy85 (n : ℤ) (z : (nativeTestConeDual21 s W).X (n+1)) :
    (nativeTestConeDual21 s W).X n :=
  actualNativeTestConeRightRaw31 s (show (-1:ℤ)+(n+1)=n by omega) r.a z.1 +
  actualNativeTestConeRightRaw31 s (show (-2:ℤ)+(n+1+1)=n by omega) r.h z.2

theorem actualTwoCellLeftHomotopyOnClosed85 (n : ℤ) (z : (nativeTestConeDual21 s W).X (n+1))
    (hz : (nativeTestConeDual21 s W).d (n+1) z = 0) :
    (nativeTestConeDual21 s W).d n (actualTwoCellLeftHomotopy85 s r n z) =
      actualNativeTestConeRightRaw31 s (zero_add (n+1)) r.w.x.val ((s.check W).app (n+1) z) - z := by
  let eₐ : (-1:ℤ)+(n+1)=n := by omega
  let eₕ : (-2:ℤ)+(n+1+1)=n := by omega
  let e : (-1:ℤ)+(n+1+1)=(n+1) := by omega
  have h₁ : (S.hom W Y).d (n+1) z.1 + S.m (zero_add (n+1+1)) s.f.val z.2 = 0 :=
    congrArg Prod.fst hz
  have h₂ : -(S.hom W X).d (n+1+1) z.2 = 0 := congrArg Prod.snd hz
  have hdy : (S.hom W Y).d (n+1) z.1 = -S.m (zero_add (n+1+1)) s.f.val z.2 := by
    calc
      _ = ((S.hom W Y).d (n+1) z.1 + S.m (zero_add (n+1+1)) s.f.val z.2) -
        S.m (zero_add (n+1+1)) s.f.val z.2 := by abel
      _ = _ := by rw [h₁,zero_sub]
  have hdx : (S.hom W X).d (n+1+1) z.2 = 0 := neg_eq_zero.mp h₂
  have hy :
      (nativeTestConeDual21 s W).d n (actualNativeTestConeRightRaw31 s eₐ r.a z.1) =
      actualNativeTestConeRightRaw31 s (zero_add (n+1)) ((nativeTestConeDual21 s Y).d (-1) r.a) z.1 +
        actualNativeTestConeRightRaw31 s e r.a (S.m (zero_add (n+1+1)) s.f.val z.2) := by
    rw [actualNativeTestConeRightRaw_d21 s eₐ r.a z.1,hdy,actualTwoCellRightNeg85]
    change _ + -(-_) = _ + _
    rw [neg_neg]
  have hx :
      (nativeTestConeDual21 s W).d n (actualNativeTestConeRightRaw31 s eₕ r.h z.2) =
      actualNativeTestConeRightRaw31 s e ((nativeTestConeDual21 s X).d (-2) r.h) z.2 := by
    rw [actualNativeTestConeRightRaw_d21 s eₕ r.h z.2,hdx,actualNativeTestConeRightRaw_zero31]
    simp [twist]
  have ex := actualTwoCellOriginalGeneratorExpansion85 s (n+1) z
  change (nativeTestConeDual21 s W).d n
    (actualNativeTestConeRightRaw31 s eₐ r.a z.1 + actualNativeTestConeRightRaw31 s eₕ r.h z.2) = _
  rw [map_add,hy,hx,actualTwoCellYBoundaryComposed85 s r (n+1) z.1,
    actualTwoCellXBoundaryComposed85 s r (n+1) z.2]
  calc
    _ = (actualNativeTestConeRightRaw31 s (zero_add (n+1)) r.w.x.val (S.m (zero_add (n+1)) s.i.val z.1) +
        actualNativeTestConeRightRaw31 s (zero_add (n+1)) r.w.x.val (S.m e s.h z.2)) -
      (actualNativeTestConeRightRaw31 s (zero_add (n+1)) (actualNativeTestConeYGen31 s) z.1 +
        actualNativeTestConeRightRaw31 s e (actualNativeTestConeXGen31 s) z.2) := by abel
    _ = _ := congrArg₂ HSub.hSub
      (actualTwoCellRightAdd85 s (zero_add (n+1)) r.w.x.val
        (S.m (zero_add (n+1)) s.i.val z.1) (S.m e s.h z.2)).symm ex

include r in
theorem actualTwoCellHomotopiesImplyTrueRepresentability85 : s.represents := by
  intro W
  constructor
  · intro n z hz
    refine ⟨actualNativeTestConeRightRaw31 s (zero_add (n+1)) r.w.x.val z,?_,
      S.m (show (-1:ℤ)+(n+1)=n by omega) r.w.b z,actualTwoCellSectionGivesAllSurjectiveCycles85 s r n z hz⟩
    rw [actualTwoCellInverseCommutesD85 s r,hz,actualNativeTestConeRightRaw_zero31]
  · rintro n x hx ⟨b,db⟩
    refine ⟨actualNativeTestConeRightRaw31 s (zero_add n) r.w.x.val b - actualTwoCellLeftHomotopy85 s r n x,?_⟩
    rw [map_sub,actualTwoCellInverseCommutesD85 s r,db,actualTwoCellLeftHomotopyOnClosed85 s r n x hx]
    abel

theorem actualNativeTestRepresentabilityIsFiniteTwoCellData85 :
    s.represents ↔ Nonempty (NativeTwoCellConeHomotopies85 s) :=
  ⟨fun hs => ⟨actualExtractTwoCellHomotopies85 s hs⟩,
    fun ⟨p⟩ => actualTwoCellHomotopiesImplyTrueRepresentability85 s p⟩

theorem actualEveryStrictDGMapPreservesRepresentedTests85 {U : Type w'} {T : Table.{u,v,w'} k U} {f : O → U}
    (g : S.StrictConeFunctor31 T f) (hs : s.represents) : (g.pushTest s).represents :=
  actualTwoCellHomotopiesImplyTrueRepresentability85 (g.pushTest s)
    (actualStrictSendTwoCellHomotopies85 s g (actualExtractTwoCellHomotopies85 s hs))

theorem actualEveryStrictDGMapPreservesConnectingClass85 {U : Type w'} {T : Table.{u,v,w'} k U} {f : O → U}
    (g : S.StrictConeFunctor31 T f) (hs : s.represents) :
    onH (g.map Z X) (0+1) (actualNativeTestConnectingClass31 s hs) =
      actualNativeTestConnectingClass31 (g.pushTest s) (actualEveryStrictDGMapPreservesRepresentedTests85 s g hs) :=
  actualStrictPushPreservesSpecifiedConnectingArrow85 g s hs _

#print axioms actualTwoCellLeftHomotopyOnClosed85
#print axioms actualNativeTestRepresentabilityIsFiniteTwoCellData85
#print axioms actualEveryStrictDGMapPreservesRepresentedTests85
#print axioms actualEveryStrictDGMapPreservesConnectingClass85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end