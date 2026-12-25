import HigherReconstruction.DiagonalBRTVStrictConeFunctorHGradedOps31
import HigherReconstruction.DiagonalBRTVNativeTestProjectionNormalized31

/- A strict dg functor applied to a represented cone sends its original
connecting class to the original connecting class of the pushed Test,
provided that same pushed Test represents. This is a statement about
the actual degree-one arrow (and its sign), not uniqueness of a cone
object. The dg functor is not assumed fully faithful or an equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTower DiagonalTriangle DiagonalClasses
universe u v w w'
variable {k : Type u} [Field k] {O : Type w} {U : Type w'}
  {S : Table.{u,v,w} k O} {T : Table.{u,v,w'} k U} {F : O → U}
  (g : S.StrictConeFunctor31 T F) {X Y Z : O} (s : S.Test X Y Z)
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 800000

def actualStrictPushRepresentedConeCoordinates85 (W : O) :
    Chain (mappingCone (Table.post W s.f)) (mappingCone (Table.post (F W) (g.pushTest s).f)) where
  app n := (((g.map W Y).app n).comp (LinearMap.fst k _ _)).prod
      (((g.map W X).app (n+1)).comp (LinearMap.snd k _ _))
  comm n z := by
    apply Prod.ext
    · change (T.hom (F W) (F Y)).d n ((g.map W Y).app n z.1) +
          T.m (zero_add (n+1)) ((g.map X Y).app 0 s.f.val) ((g.map W X).app (n+1) z.2) =
        (g.map W Y).app (n+1) ((S.hom W Y).d n z.1 + S.m (zero_add (n+1)) s.f.val z.2)
      rw [(g.map W Y).comm,map_add,g.comp]
    · change -(T.hom (F W) (F X)).d (n+1) ((g.map W X).app (n+1) z.2) =
        (g.map W X).app (n+1+1) (-(S.hom W X).d (n+1) z.2)
      rw [(g.map W X).comm,map_neg]

theorem actualStrictPushConeOriginalCheck85 (W : O) (n : ℤ)
    (a : H (mappingCone (Table.post W s.f)) n) :
    onH ((g.pushTest s).check (F W)) n (onH (actualStrictPushRepresentedConeCoordinates85 g s W) n a) =
      onH (g.map W Z) n (onH (s.check W) n a) := by
  obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective a
  change onH ((g.pushTest s).check (F W)) n
      (onH (actualStrictPushRepresentedConeCoordinates85 g s W) n (cls (mappingCone (Table.post W s.f)) n z)) =
    onH (g.map W Z) n (onH (s.check W) n (cls (mappingCone (Table.post W s.f)) n z))
  simp only [onH_cls]
  apply congrArg (cls (T.hom (F W) (F Z)) n)
  apply Subtype.ext
  let e : (-1:ℤ)+(n+1)=n := by omega
  change T.m (zero_add n) ((g.map Y Z).app 0 s.i.val) ((g.map W Y).app n z.val.1) +
    T.m e ((g.map X Z).app (-1) s.h) ((g.map W X).app (n+1) z.val.2) =
    (g.map W Z).app n (S.m (zero_add n) s.i.val z.val.1 + S.m e s.h z.val.2)
  rw [map_add,g.comp,g.comp]

theorem actualStrictPushConeOriginalProjection85 (W : O) (n : ℤ)
    (a : H (mappingCone (Table.post W s.f)) n) :
    actualNativeConeProjectionH31 (Table.post (F W) (g.pushTest s).f) n
        (onH (actualStrictPushRepresentedConeCoordinates85 g s W) n a) =
      onH (g.map W X) (n+1) (actualNativeConeProjectionH31 (Table.post W s.f) n a) := by
  obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective a
  change actualNativeConeProjectionH31 (Table.post (F W) (g.pushTest s).f) n
      (onH (actualStrictPushRepresentedConeCoordinates85 g s W) n (cls (mappingCone (Table.post W s.f)) n z)) =
    onH (g.map W X) (n+1) (actualNativeConeProjectionH31 (Table.post W s.f) n
      (cls (mappingCone (Table.post W s.f)) n z))
  rw [onH_cls,actualNativeConeProjectionH_cls31,actualNativeConeProjectionH_cls31,onH_cls]
  exact congrArg (cls (T.hom (F W) (F X)) (n+1)) (Subtype.ext rfl)

theorem actualStrictPushPreservesSpecifiedConnectingArrow85
    (hs : s.represents) (hq : (g.pushTest s).represents) :
    onH (g.map Z X) (0+1) (actualNativeTestConnectingClass31 s hs) =
      actualNativeTestConnectingClass31 (g.pushTest s) hq := by
  obtain ⟨x,hx⟩ := (onH_bij (s.check Z) (hs Z) 0).surjective (S.ident Z)
  have h₁ : actualNativeConeProjectionH31 (Table.post Z s.f) 0 x =
      actualNativeTestConnectingClass31 s hs := by
    rw [actualNativeTestProjection_matchesCompNormalized31 s hs 0 x,hx,
      (Table.unitH (actualNativeTestConnectingClass31 s hs)).2]
  have h₂ : onH ((g.pushTest s).check (F Z)) 0
      (onH (actualStrictPushRepresentedConeCoordinates85 g s Z) 0 x) = T.ident (F Z) := by
    rw [actualStrictPushConeOriginalCheck85,hx,g.onHUnit31]
  have h₃ : actualNativeConeProjectionH31 (Table.post (F Z) (g.pushTest s).f) 0
      (onH (actualStrictPushRepresentedConeCoordinates85 g s Z) 0 x) =
      actualNativeTestConnectingClass31 (g.pushTest s) hq := by
    rw [actualNativeTestProjection_matchesCompNormalized31 (g.pushTest s) hq,h₂,
      (Table.unitH (actualNativeTestConnectingClass31 (g.pushTest s) hq)).2]
  exact ((congrArg (onH (g.map Z X) (0+1)) h₁).symm.trans
    (actualStrictPushConeOriginalProjection85 g s Z 0 x).symm).trans h₃

#print axioms actualStrictPushConeOriginalCheck85
#print axioms actualStrictPushConeOriginalProjection85
#print axioms actualStrictPushPreservesSpecifiedConnectingArrow85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end