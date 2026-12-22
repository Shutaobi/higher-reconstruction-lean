import HigherReconstruction.DiagonalBRTVNativeRightTwoTermFragment31
import HigherReconstruction.DiagonalBRTVNativeRightHullConeDisplay31

/-! On the actual same native arrow class used by W₂, choose its original
cycle representative and exhibit the formal two-term right-module cone
in the same literal full fragment. The represented cone is isomorphic
to this object before any localization, by the proved two homotopies. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory DiagonalRight NativeSizedDGRight31
open DiagonalClasses (pick cls_pick)
universe u
variable {k : Type u} [Field k] {S : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k S} {A B Z : S}

def nativeRightTwoTermConeOfClass31 (f : L.Hom A B 0) :
    OriginalHZeroObj31 (NativeRightTwoTermTable31 L) :=
  ⟨.cone (pick (L.hom A B) 0 f)⟩

theorem nativeRightTwoTermConeOfClass_display31
    (f : L.Hom A B 0) (h : L.ConeOverClass31 f Z) :
    Nonempty ((nativeRightTwoTermSingleton31 L).obj ⟨Z⟩ ≅ nativeRightTwoTermConeOfClass31 f) := by
  let g : L.ZMap A B 0 := pick (L.hom A B) 0 f
  have e : degreeZero g = f := cls_pick f
  have h' : L.ConeOverClass31 (degreeZero g) Z :=
    Eq.mp (congrArg (fun a : L.Hom A B 0 => L.ConeOverClass31 a Z) e.symm) h
  obtain ⟨c,ec,hc⟩ := (coneOverClass31_hasCone g Z).mp h'
  obtain ⟨m,_⟩ := c.singletonRightCone_match31 hc
  let T := sizedRightAllTable31 (singletonRightSource31 L)
  have m' : Nonempty (T.Match (singletonRightCone31 g) (singletonRightRep31 L Z)) :=
    Eq.mp (congrArg (fun q : L.ZMap A B 0 =>
      Nonempty (T.Match (singletonRightCone31 q) (singletonRightRep31 L Z))) ec) ⟨m⟩
  obtain ⟨n⟩ := m'
  let j := nativeRightFullHZeroIncl31 (nativeLiteralRightTwoTermReal31 L)
  exact ⟨j.preimageIso (originalHZeroMatchIso31 T n).symm⟩

#print axioms nativeRightTwoTermConeOfClass31
#print axioms nativeRightTwoTermConeOfClass_display31
end HigherReconstruction.PointRecovery.Morita.Table
end
