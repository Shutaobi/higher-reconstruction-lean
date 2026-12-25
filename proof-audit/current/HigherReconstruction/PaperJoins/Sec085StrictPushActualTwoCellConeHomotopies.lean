import HigherReconstruction.PaperJoins.Sec085StrictNativeDGPreservesActualConnectingArrow
import HigherReconstruction.DiagonalBRTVNativeTestDualXPrimitive21

/- Finite, original-table evidence for the comparison of a two-cell
cone with yZ. The two primitives are generators for a *single coherent*
left homotopy. We extract them from actual representability and send
everything along a strict dg functor using only chain operations. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTower DiagonalTriangle DiagonalClasses
universe u v w w'
variable {k : Type u} [Field k] {O : Type w} {U : Type w'}
  {S : Table.{u,v,w} k O} {T : Table.{u,v,w'} k U} {F : O → U}
  {X Y Z : O} (s : S.Test X Y Z)
set_option autoImplicit false
set_option maxRecDepth 6700
set_option maxHeartbeats 850000

structure NativeTwoCellConeHomotopies85 where
  w : NativeTestIdConeLift31 s
  a : (nativeTestConeDual21 s Y).X (-1)
  da : (nativeTestConeDual21 s Y).d (-1) a = nativeTestDualEndpointY21 s w
  h : (nativeTestConeDual21 s X).X (-2)
  dh : (nativeTestConeDual21 s X).d (-2) h = nativeTestDualEndpointX21 s w a

def actualExtractTwoCellHomotopies85 (hs : s.represents) : NativeTwoCellConeHomotopies85 s := by
  classical
  let w := actualNativeTest_chooseIdConeLift31 s hs
  have pieces : Nonempty (NativeTwoCellConeHomotopies85 s) := by
    obtain ⟨a,da,b,db⟩ := nativeTestDualEndpointY_primitive21 s w hs
    obtain ⟨h,dh⟩ := nativeTestDualEndpointX_primitive21 s w hs a b da db
    exact ⟨⟨w,a,da,h,dh⟩⟩
  exact Classical.choice pieces

variable (g : S.StrictConeFunctor31 T F)

theorem actualStrictRawConeCheckSquare85 (W : O) (n : ℤ)
    (z : (mappingCone (Table.post W s.f)).X n) :
    ((g.pushTest s).check (F W)).app n ((actualStrictPushRepresentedConeCoordinates85 g s W).app n z) =
      (g.map W Z).app n ((s.check W).app n z) := by
  let e : (-1:ℤ)+(n+1)=n := by omega
  change T.m (zero_add n) ((g.map Y Z).app 0 s.i.val) ((g.map W Y).app n z.1) +
    T.m e ((g.map X Z).app (-1) s.h) ((g.map W X).app (n+1) z.2) =
    (g.map W Z).app n (S.m (zero_add n) s.i.val z.1 + S.m e s.h z.2)
  rw [map_add,g.comp,g.comp]

def actualStrictPushIdentityConeLift85 (w : NativeTestIdConeLift31 s) :
    NativeTestIdConeLift31 (g.pushTest s) where
  x := onCycles (actualStrictPushRepresentedConeCoordinates85 g s Z) 0 w.x
  b := (g.map Z Z).app (-1) w.b
  eq := by
    let db : (S.hom Z Z).X 0 := (S.hom Z Z).d (-1) w.b
    let db' : (T.hom (F Z) (F Z)).X 0 := (T.hom (F Z) (F Z)).d (-1) ((g.map Z Z).app (-1) w.b)
    have ev : (s.check Z).app 0 w.x.val + db = S.id Z := w.eq
    have dc : db' = (g.map Z Z).app 0 db := (g.map Z Z).comm (-1) w.b
    change ((g.pushTest s).check (F Z)).app 0
      ((actualStrictPushRepresentedConeCoordinates85 g s Z).app 0 w.x.val) + db' = T.id (F Z)
    calc
      _ = (g.map Z Z).app 0 ((s.check Z).app 0 w.x.val) + (g.map Z Z).app 0 db :=
        congrArg₂ HAdd.hAdd (actualStrictRawConeCheckSquare85 s g Z 0 w.x.val) dc
      _ = (g.map Z Z).app 0 ((s.check Z).app 0 w.x.val + db) := (map_add _ _ _).symm
      _ = _ := (congrArg ((g.map Z Z).app 0) ev).trans (g.unit Z)

theorem actualStrictPushConeRightMultiplication85 {W V : O} {p q n : ℤ} (e : p+q=n)
    (z : (nativeTestConeDual21 s V).X p) (b : (S.hom W V).X q) :
    (actualStrictPushRepresentedConeCoordinates85 g s W).app n (actualNativeTestConeRightRaw31 s e z b) =
      actualNativeTestConeRightRaw31 (g.pushTest s) e
        ((actualStrictPushRepresentedConeCoordinates85 g s V).app p z) ((g.map W V).app q b) := by
  exact Prod.ext (g.comp e z.1 b) (g.comp (show (p+1)+q=n+1 by omega) z.2 b)

theorem actualStrictPushConeYGenerator85 :
    (actualStrictPushRepresentedConeCoordinates85 g s Y).app 0 (actualNativeTestConeYGen31 s) =
      actualNativeTestConeYGen31 (g.pushTest s) := by
  exact Prod.ext (g.unit Y) (map_zero ((g.map Y X).app (0+1)))

theorem actualStrictPushConeXGenerator85 :
    (actualStrictPushRepresentedConeCoordinates85 g s X).app (-1) (actualNativeTestConeXGen31 s) =
      actualNativeTestConeXGen31 (g.pushTest s) := by
  exact Prod.ext (map_zero ((g.map X Y).app (-1))) (g.unit X)

def actualStrictSendTwoCellHomotopies85 (r : NativeTwoCellConeHomotopies85 s) :
    NativeTwoCellConeHomotopies85 (g.pushTest s) where
  w := actualStrictPushIdentityConeLift85 s g r.w
  a := (actualStrictPushRepresentedConeCoordinates85 g s Y).app (-1) r.a
  da := by
    rw [(actualStrictPushRepresentedConeCoordinates85 g s Y).comm,r.da]
    change (actualStrictPushRepresentedConeCoordinates85 g s Y).app 0
        (actualNativeTestConeRightRaw31 s (zero_add (0:ℤ)) r.w.x.val s.i.val - actualNativeTestConeYGen31 s) =
      actualNativeTestConeRightRaw31 (g.pushTest s) (zero_add (0:ℤ))
        ((actualStrictPushRepresentedConeCoordinates85 g s Z).app 0 r.w.x.val) ((g.map Y Z).app 0 s.i.val) -
        actualNativeTestConeYGen31 (g.pushTest s)
    rw [map_sub,actualStrictPushConeRightMultiplication85,actualStrictPushConeYGenerator85]
  h := (actualStrictPushRepresentedConeCoordinates85 g s X).app (-2) r.h
  dh := by
    rw [(actualStrictPushRepresentedConeCoordinates85 g s X).comm,r.dh]
    change (actualStrictPushRepresentedConeCoordinates85 g s X).app (-1)
      (actualNativeTestConeRightRaw31 s (zero_add (-1:ℤ)) r.w.x.val s.h -
        actualNativeTestConeXGen31 s - actualNativeTestConeRightRaw31 s (add_zero (-1:ℤ)) r.a s.f.val) =
        actualNativeTestConeRightRaw31 (g.pushTest s) (zero_add (-1:ℤ))
          ((actualStrictPushRepresentedConeCoordinates85 g s Z).app 0 r.w.x.val) ((g.map X Z).app (-1) s.h) -
        actualNativeTestConeXGen31 (g.pushTest s) - actualNativeTestConeRightRaw31 (g.pushTest s) (add_zero (-1:ℤ))
          ((actualStrictPushRepresentedConeCoordinates85 g s Y).app (-1) r.a) ((g.map X Y).app 0 s.f.val)
    rw [map_sub,map_sub,actualStrictPushConeRightMultiplication85,actualStrictPushConeXGenerator85,
      actualStrictPushConeRightMultiplication85]

#print axioms actualExtractTwoCellHomotopies85
#print axioms actualStrictPushIdentityConeLift85
#print axioms actualStrictSendTwoCellHomotopies85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end