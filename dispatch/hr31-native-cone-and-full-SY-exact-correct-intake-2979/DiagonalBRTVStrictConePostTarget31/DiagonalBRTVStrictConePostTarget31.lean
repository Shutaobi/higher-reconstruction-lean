import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31
import HigherReconstruction.DiagonalBRTVTableTestPostTarget31

/-! A genuine strict dg functor transports a specified strong raw cone,
then the specified isomorphism of its endpoint, on the same two arrows.
No quasi-full-faithfulness of the functor is needed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.StrictConeFunctor31
open DiagonalClasses (onCycles onH onH_cls exacts cls)
universe u v w w'
variable {k : Type u} [Field k] {O : Type w} {O' : Type w'}
variable {L : Table.{u,v,w} k O} {M : Table.{u,v,w'} k O'} {F : O → O'}
variable (G : StrictConeFunctor31 L M F) {X Y Z Z' : O}

def mapClosedZero31 (x : L.ZMap X Y 0) : M.ZMap (F X) (F Y) 0 :=
  onCycles (G.map X Y) 0 x

theorem mapClosedZero_comp31 (y : L.ZMap Y Z 0) (x : L.ZMap X Y 0) :
    G.mapClosedZero31 (L.zcomp (zero_add 0) y x) =
      M.zcomp (zero_add 0) (G.mapClosedZero31 y) (G.mapClosedZero31 x) :=
  Subtype.ext (G.comp (zero_add 0) y.val x.val)

theorem mapHZero_comp31 (y : L.Hom Y Z 0) (x : L.Hom X Y 0) :
    onH (G.map X Z) 0 (L.comp (zero_add 0) y x) =
      M.comp (zero_add 0) (onH (G.map Y Z) 0 y) (onH (G.map X Y) 0 x) := by
  obtain ⟨y,rfl⟩ := (exacts (L.hom Y Z) 0).mkQ_surjective y
  obtain ⟨x,rfl⟩ := (exacts (L.hom X Y) 0).mkQ_surjective x
  change onH (G.map X Z) 0 (L.comp (zero_add 0) (cls (L.hom Y Z) 0 y) (cls (L.hom X Y) 0 x)) =
    M.comp (zero_add 0) (onH (G.map Y Z) 0 (cls (L.hom Y Z) 0 y))
      (onH (G.map X Y) 0 (cls (L.hom X Y) 0 x))
  simp only [Table.comp_cls, onH_cls]
  exact congrArg (fun z : M.ZMap (F X) (F Z) 0 => degreeZero z) (G.mapClosedZero_comp31 y x)

theorem mapHZero_ident31 (X : O) :
    onH (G.map X X) 0 (L.ident X) = M.ident (F X) := by
  change cls (M.hom (F X) (F X)) 0 (onCycles (G.map X X) 0 ⟨L.id X,L.closed X⟩) =
    cls (M.hom (F X) (F X)) 0 ⟨M.id (F X),M.closed (F X)⟩
  exact congrArg (cls (M.hom (F X) (F X)) 0) (Subtype.ext (G.unit X))

theorem mapClosedZero_invertible31 (a : L.ZMap X Y 0) (ha : L.Invertible (degreeZero a)) :
    M.Invertible (degreeZero (G.mapClosedZero31 a)) := by
  obtain ⟨b,h₁,h₂⟩ := ha
  refine ⟨onH (G.map Y X) 0 b, ?_, ?_⟩
  · change M.comp (zero_add 0) (onH (G.map Y X) 0 b)
      (onH (G.map X Y) 0 (degreeZero a)) = M.ident (F X)
    rw [← G.mapHZero_comp31, h₁, G.mapHZero_ident31]
  · change M.comp (zero_add 0) (onH (G.map X Y) 0 (degreeZero a))
      (onH (G.map Y X) 0 b) = M.ident (F Y)
    rw [← G.mapHZero_comp31, h₂, G.mapHZero_ident31]

def pushConePostTarget31 (c : L.Test X Y Z) (a : L.ZMap Z Z' 0) : M.Test (F X) (F Y) (F Z') :=
  (G.pushTest c).postTarget31 (G.mapClosedZero31 a)

theorem pushConePostTarget_represents31 {c : L.Test X Y Z}
    (d : SplitConeMatrix31 c) (a : L.ZMap Z Z' 0) (ha : L.Invertible (degreeZero a)) :
    (G.pushConePostTarget31 c a).represents :=
  Test.postTarget_represents31 _ _ (G.pushSplit d).represents (G.mapClosedZero_invertible31 a ha)

theorem pushConePostTarget_f31 (c : L.Test X Y Z) (a : L.ZMap Z Z' 0) :
    (G.pushConePostTarget31 c a).f = G.mapClosedZero31 c.f := rfl

theorem pushConePostTarget_i31 (c : L.Test X Y Z) (a : L.ZMap Z Z' 0) :
    (G.pushConePostTarget31 c a).i = G.mapClosedZero31 (c.postTarget31 a).i :=
  (G.mapClosedZero_comp31 a c.i).symm

#print axioms mapClosedZero_comp31
#print axioms mapHZero_comp31
#print axioms mapHZero_ident31
#print axioms mapClosedZero_invertible31
#print axioms pushConePostTarget31
#print axioms pushConePostTarget_represents31
#print axioms pushConePostTarget_f31
#print axioms pushConePostTarget_i31
end HigherReconstruction.PointRecovery.Morita.Table.StrictConeFunctor31
end
