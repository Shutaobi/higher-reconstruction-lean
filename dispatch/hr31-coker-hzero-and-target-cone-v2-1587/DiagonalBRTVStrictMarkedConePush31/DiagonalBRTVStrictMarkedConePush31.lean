import HigherReconstruction.DiagonalBRTVMarkedSplitCone31
import HigherReconstruction.DiagonalBRTVMarkedConeClass31

/-! A strict dg map preserves a given strong cone by transporting
the actual finite cone matrices. No quasi-fully-faithfulness of that
map, or arbitrary-triangles assumption, is needed for this test. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower
open DiagonalClasses (onCycles)
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {F : S → T}
variable {X Y Z : S}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

/-- The unital chain-map and composition part of a strict dg functor,
without adding quasi-isomorphisms as fields. -/
structure StrictConeFunctor31 (L : Table.{u,v,w} k S) (M : Table.{u,v,t} k T)
    (F : S → T) where
  map : ∀ x y, Chain (L.hom x y) (M.hom (F x) (F y))
  unit : ∀ x, (map x x).app 0 (L.id x) = M.id (F x)
  comp : ∀ {a b c : S} {i j n : ℤ} (e : i+j=n)
      (f : (L.hom b c).X i) (g : (L.hom a b).X j),
    (map a c).app n (L.m e f g) = M.m e ((map b c).app i f) ((map a b).app j g)

namespace StrictConeFunctor31
variable (G : StrictConeFunctor31 L M F)

def pushTest (c : L.Test X Y Z) : M.Test (F X) (F Y) (F Z) where
  f := onCycles (G.map X Y) 0 c.f
  i := onCycles (G.map Y Z) 0 c.i
  h := (G.map X Z).app (-1) c.h
  dh := by
    change (M.hom (F X) (F Z)).d (-1) ((G.map X Z).app (-1) c.h) =
      M.m (zero_add (0:ℤ)) ((G.map Y Z).app 0 c.i.val) ((G.map X Y).app 0 c.f.val)
    rw [(G.map X Z).comm,c.dh]
    exact G.comp (zero_add (0:ℤ)) c.i.val c.f.val

def pushSplit {c : L.Test X Y Z} (d : SplitConeMatrix31 c) : SplitConeMatrix31 (G.pushTest c) where
  p := (G.map Z Y).app 0 d.p
  q := (G.map Z X).app 1 d.q
  pi := by
    change M.m (zero_add (0:ℤ)) ((G.map Z Y).app 0 d.p) ((G.map Y Z).app 0 c.i.val) =
      M.id (F Y)
    rw [← G.comp,d.pi,G.unit]
  pj := by
    change M.m (zero_add (-1:ℤ)) ((G.map Z Y).app 0 d.p) ((G.map X Z).app (-1) c.h) = 0
    rw [← G.comp,d.pj,map_zero]
  qi := by
    change M.m (add_zero (1:ℤ)) ((G.map Z X).app 1 d.q) ((G.map Y Z).app 0 c.i.val) = 0
    rw [← G.comp,d.qi,map_zero]
  qj := by
    change M.m (show (1:ℤ)+(-1)=0 by decide) ((G.map Z X).app 1 d.q) ((G.map X Z).app (-1) c.h) =
      M.id (F X)
    rw [← G.comp,d.qj,G.unit]
  split := by
    change M.m (zero_add (0:ℤ)) ((G.map Y Z).app 0 c.i.val) ((G.map Z Y).app 0 d.p) +
      M.m (show (-1:ℤ)+1=0 by decide) ((G.map X Z).app (-1) c.h) ((G.map Z X).app 1 d.q) =
        M.id (F Z)
    rw [← G.comp,← G.comp,← map_add,d.split,G.unit]

theorem pushClassCone31 {c : L.Test X Y Z} (d : SplitConeMatrix31 c)
    (f : M.ZMap (F X) (F Y) 0)
    (same : degreeZero (onCycles (G.map X Y) 0 c.f) = degreeZero f) :
    HasCone f (F Z) := by
  let c' := G.pushTest c
  have h := (coneOverClass31_hasCone c'.f (F Z)).mpr (G.pushSplit d).hasCone
  change M.ConeOverClass31 (degreeZero (onCycles (G.map X Y) 0 c.f)) (F Z) at h
  rw [same] at h
  exact (coneOverClass31_hasCone f (F Z)).mp h

#print axioms pushTest
#print axioms pushSplit
#print axioms pushClassCone31
end StrictConeFunctor31
end HigherReconstruction.PointRecovery.Morita.Table
end
