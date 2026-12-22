import HigherReconstruction.DiagonalBRTVTableHomLiftPre31

/-! Transport native representable cone tests as well as all integral
shifts to the actual Hom lift. The proof still computes the same two
mapping cone components, with ULift applied componentwise. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower (Quasi)
open DiagonalTriangle (mappingCone)
universe u v w
variable {k : Type u} [Field k] {O : Type w} {T : Table.{u,v,w} k O} {X Y Z : O}

def upTest31 (c : T.Test X Y Z) : (liftTable T).Test X Y Z where
  f := ⟨ULift.up c.f.val,congrArg ULift.up c.f.property⟩
  i := ⟨ULift.up c.i.val,congrArg ULift.up c.i.property⟩
  h := ULift.up c.h
  dh := congrArg ULift.up c.dh

theorem upTest_represents31 {c : T.Test X Y Z} (hc : c.represents) : (upTest31 c).represents := by
  intro W
  constructor
  · intro n y hy
    obtain ⟨z,hz,t,ht⟩ := (hc W).lift n y.down (congrArg ULift.down hy)
    refine ⟨(ULift.up z.1,ULift.up z.2),Prod.ext ?_ ?_,ULift.up t,?_⟩
    · exact congrArg ULift.up (congrArg Prod.fst hz)
    · exact congrArg ULift.up (congrArg Prod.snd hz)
    · exact congrArg ULift.up ht
  · intro n x hx
    rintro ⟨y,hy⟩
    let x' : (mappingCone (Table.post W c.f)).X (n+1) := (x.1.down,x.2.down)
    have h' : (mappingCone (Table.post W c.f)).d (n+1) x' = 0 :=
      Prod.ext (congrArg ULift.down (congrArg Prod.fst hx)) (congrArg ULift.down (congrArg Prod.snd hx))
    obtain ⟨z,hz⟩ := (hc W).detect n x' h' ⟨y.down,congrArg ULift.down hy⟩
    exact ⟨(ULift.up z.1,ULift.up z.2),Prod.ext
      (congrArg ULift.up (congrArg Prod.fst hz))
      (congrArg ULift.up (congrArg Prod.snd hz))⟩

theorem liftTable_pretriangulated31 (h : T.Pretriangulated) : (liftTable T).Pretriangulated := by
  constructor
  · intro X n
    obtain ⟨Y,a,b,ha,hb⟩ := h.1 X n
    refine ⟨Y,liftHGradeEquiv31 (T.hom Y X) n a,liftHGradeEquiv31 (T.hom X Y) (-n) b,?_,?_⟩
    · rw [← liftHGrade_comp31 T,ha,liftHGrade_ident31 T]
    · rw [← liftHGrade_comp31 T,hb,liftHGrade_ident31 T]
  · intro X Y f
    let f' : T.ZMap X Y 0 := ⟨f.val.down,congrArg ULift.down f.property⟩
    obtain ⟨Z,c,hf,hc⟩ := h.2 X Y f'
    refine ⟨Z,upTest31 c,?_,upTest_represents31 hc⟩
    apply Subtype.ext
    exact congrArg (fun x : T.ZMap X Y 0 => ULift.up x.val) hf

#print axioms upTest31
#print axioms upTest_represents31
#print axioms liftTable_pretriangulated31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
