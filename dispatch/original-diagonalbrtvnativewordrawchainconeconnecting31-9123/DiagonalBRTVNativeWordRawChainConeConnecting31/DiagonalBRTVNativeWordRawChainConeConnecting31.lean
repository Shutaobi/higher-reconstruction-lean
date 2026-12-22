import HigherReconstruction.DiagonalBRTVNativeWordRawChainCone31
import HigherReconstruction.DiagonalBRTVNativeTestConnectingClass31

/-! The actual connecting class of the literal raw-cone Test, in the
native word table. The inverse of the same pushed split supplies an
identity lift with zero boundary. Its second component is the actual
length-zero strict image of the positive degree-one source projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh PointRecovery.Morita DiagonalTriangle DiagonalTower
open DiagonalClasses (cycles cls)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

local notation "TW" => nativeWordTable31 k K
local notation "JI" => nativeBoundedZeroIngress31 k K

def nativeWordRawChainConeSplitFromChain31 (g : A ⟶ B) :
    Table.SplitConeMatrix31 (nativeWordRawChainConeTest31 k K g) :=
  let v := ofChain (A:=A) (B:=B) g
  (JI).pushSplit (nativeBoundedZeroConeSplit31 k K v.val v.property)

def nativeWordRawChainConeIdLift31 (g : A ⟶ B) :
    NativeTestIdConeLift31 (nativeWordRawChainConeTest31 k K g) := by
  let C := chainCone31 g
  let t : (TW).Test A B C := nativeWordRawChainConeTest31 k K g
  let d : Table.SplitConeMatrix31 t := nativeWordRawChainConeSplitFromChain31 k K g
  let D := mappingCone (Table.post C t.f)
  let x : D.X 0 := d.read C 0 ((TW).id C)
  have chk : (t.check C).app 0 x = (TW).id C := d.read_right C 0 ((TW).id C)
  have hx : D.d 0 x = 0 := by
    apply (d.read_left C (0+1)).injective
    calc
      (t.check C).app (0+1) (D.d 0 x) =
          ((TW).hom C C).d 0 ((t.check C).app 0 x) :=
        ((t.check C).comm 0 x).symm
      _ = 0 := (congrArg (fun w => ((TW).hom C C).d 0 w) chk).trans ((TW).closed C)
      _ = (t.check C).app (0+1) 0 := ((t.check C).app (0+1)).map_zero.symm
  let e : (-1:ℤ)+1=0 := by decide
  have castZero {i j : ℤ} (h : i=j) :
      cast (congrArg ((TW).hom C C).X h) (0 : ((TW).hom C C).X i) =
        (0 : ((TW).hom C C).X j) := by
    cases h
    rfl
  have dz : cast (congrArg ((TW).hom C C).X e) (((TW).hom C C).d (-1) 0) =
      (0 : ((TW).hom C C).X 0) :=
    (congrArg (cast (congrArg ((TW).hom C C).X e))
      (map_zero (((TW).hom C C).d (-1)))).trans (castZero e)
  refine ⟨⟨x,hx⟩,0,?_⟩
  exact (congrArg (fun z : ((TW).hom C C).X 0 => (t.check C).app 0 x + z) dz).trans
    ((add_zero _).trans chk)

def nativeWordRawChainConeSourceCycle31 (g : A ⟶ B) :
    cycles ((TW).hom (chainCone31 g) A) (0+1) :=
  actualNativeConeSecondCycle31
    (Table.post (chainCone31 g) (nativeWordRawChainConeTest31 k K g).f)
    (nativeWordRawChainConeIdLift31 k K g).x

theorem nativeWordRawChainConeSourceCycle_val31 (g : A ⟶ B) :
    let v := ofChain (A:=A) (B:=B) g
    (nativeWordRawChainConeSourceCycle31 k K g).val =
      ((JI).map (chainCone31 g) A).app 1 (ULift.up (NativeCone31.sourceOut v.val v.property)) := by
  dsimp only
  let C := chainCone31 g
  let d := nativeWordRawChainConeSplitFromChain31 k K g
  calc
    _ = (d.read C 0 ((TW).id C)).2 := rfl
    _ = d.q := ((TW).unit d.q).2
    _ = _ := rfl

theorem nativeWordRawChainConeConnecting_class31 (g : A ⟶ B) :
    actualNativeTestConnectingClass31
        (nativeWordRawChainConeTest31 k K g) (nativeWordRawChainConeTest_represents31 k K g) =
      cls ((TW).hom (chainCone31 g) A) (0+1) (nativeWordRawChainConeSourceCycle31 k K g) :=
  actualNativeTestConnectingClass_anyLift31
    (nativeWordRawChainConeTest31 k K g) (nativeWordRawChainConeTest_represents31 k K g)
    (nativeWordRawChainConeIdLift31 k K g)

#print axioms nativeWordRawChainConeIdLift31
#print axioms nativeWordRawChainConeSourceCycle_val31
#print axioms nativeWordRawChainConeConnecting_class31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
