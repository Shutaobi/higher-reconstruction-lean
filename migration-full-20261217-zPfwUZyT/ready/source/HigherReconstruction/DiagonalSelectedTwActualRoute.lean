import HigherReconstruction.DiagonalSelectedTwGlueTable
import HigherReconstruction.DiagonalSelectedTwWideTest
import HigherReconstruction.DiagonalSelectedTwRightComplete
import HigherReconstruction.DiagonalResolutionLeg
import HigherReconstruction.DiagonalBRTVTransferClosed
import HigherReconstruction.DiagonalBRTVAdmitHull
/-! Objectwise K-injective resolutions give a zigzag through a common
dg table. No enriched choice of resolutions and no functorial replacement
is required. The distinguished free module stays marked. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.DGRight
open DiagonalRight DiagonalTower DiagonalWeights DiagonalEnriched DiagonalTriangle
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
variable {k : Type} [Field k] {A : Table.{0,0,0} k Unit}
    {C : Category.{0,0,1} k} {Q : Source.{0,0,0} k}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 8200


open DiagonalClasses.Change

theorem match_resolution {U : ModuleR Q} (R S : Resolution U) :
    Nonempty ((all Q).Match R.J S.J) := by
  have w : (all Q).Invertible (x:=R.J) (y:=S.J) (leg R S) :=
    ⟨leg S R,leg_inverse R S,leg_inverse S R⟩
  exact w.matching

theorem transitive {X Y Z : C.Obj} (x : C.dg.Hull X Y) (y : C.dg.Hull Y Z) :
    C.dg.Hull X Z := by
  induction y with
  | base => exact x
  | summand e _ ih => exact .summand e ih
  | cone e _ _ ih jh => exact .cone e ih jh

namespace Restriction

variable (F : A.Embedding C.dg) (J : ∀ i : C.Obj, Resolution (obj F i))
    (S : Resolution (hom A ()))

def base : Resolution (hom A ()) where
  J := (J (fx F)).J
  unit := (J (fx F)).unit.comp (regular F)
  iso i := ((J (fx F)).iso i).comp (regular_quasi F i)
  localizes := (J (fx F)).localizes

def η (i : C.Obj) : (all (src A)).ZMap (obj F i) ((J i).J) 0 :=
  ⟨closedMap (J i).unit,closed_d _⟩

def middle : Category.{0,0,1} k :=
  ⟨C.Obj,Bridge.tab (dg F) (fun i => (J i).J) (η F J)⟩

def fst : (middle F J).dg.Arrow C.dg := by
  refine Bridge.left (dg F) (fun i => (J i).J) (η F J) ?_
  intro x y
  have q := (J y).localizes _ _ (J x).unit (J x).iso
  refine q.congr ?_
  intro n u
  exact before_eq (J x).unit u

def path : Route (middle F J) C :=
  .forward ⟨⟨id,fst F J⟩,fun y => ⟨y,⟨Table.Match.refl C.dg y⟩⟩⟩

def snd (gen : ∀ i, C.dg.Hull (fx F) i) :
    (middle F J).dg.Embedding (all (src A)) :=
  Bridge.right (dg F) (fun i => (J i).J) (η F J) (fun x y => quasi F (J y) x (gen x))

def standard : Category.{0,0,1} k := (category (src A)).hull S.J

def generator : (standard S).Obj := ⟨S.J,.base⟩

theorem in_standard (gen : ∀ i, C.dg.Hull (fx F) i) (z : C.Obj) :
    (all (src A)).Hull S.J (J z).J := by
  obtain ⟨t⟩ := match_resolution S (base F J)
  have h : (middle F J).dg.Hull (fx F) z :=
    ((path F J).hull_iff (X:=z) (K:=fx F) (T:=fx F) (A:=z)
      ⟨Table.Match.refl _ _⟩ ⟨Table.Match.refl _ _⟩).mpr (gen z)
  exact transitive (C:=category (src A)) (Table.Hull.replete t .base)
    (enters (snd F J gen) (all_cones _) h)

def land (gen : ∀ i, C.dg.Hull (fx F) i) :
    (middle F J).dg.Embedding (standard S).dg :=
  ⟨fun i => ⟨(J i).J,in_standard F J S gen i⟩,(snd F J gen).arrow⟩

theorem marked (gen : ∀ i, C.dg.Hull (fx F) i) :
    Nonempty ((standard S).dg.Match ((land F J S gen).obj (fx F)) (generator S)) := by
  obtain ⟨t⟩ := match_resolution (base F J) S
  exact ⟨⟨t.f,t.g,t.gf,t.fg⟩⟩

include J in
theorem route (h : C.dg.Pretriangulated) (s : Table.Karoubi.closed C.dg)
    (gen : ∀ i, C.dg.Hull (fx F) i) :
    ∃ p : Route C (standard S), p.carries (fx F) (generator S) := by
  let U := land F J S gen
  let l := fst F J
  have c := l.cones.mpr h.2
  have b := l.shifts.mpr h.1
  have d := (Table.Karoubi.arrow_iff l).mpr s
  have t : (standard S).dg.Pretriangulated := Table.Hull.pre (L:=all (src A)) S.J (pre _)
  obtain ⟨m⟩ := marked F J S gen
  have family {x z : (standard S).Obj} (u : (standard S).dg.Hull x z)
      (eq : (standard S).dg.Match (U.obj (fx F)) x) : (standard S).dg.Span U.obj z := by
    induction u with
    | base =>
      exact .summand (n:=0) ⟨Table.degreeZero eq.g,Table.degreeZero eq.f,eq.fg⟩ (.base (fx F))
    | summand e _ ih => exact .summand e ih
    | cone e _ _ ih jh => exact .cone e ih jh
  have allz (z : (standard S).Obj) : (standard S).dg.Span U.obj z :=
    family (Table.Hull.generator (L:=all (src A)) S.J z) m
  exact ⟨(path F J).symm.trans (.forward ⟨U,U.dense c t.2 allz b d⟩),
    fx F,⟨Table.Match.refl _ _⟩,⟨m⟩⟩

#print axioms match_resolution
#print axioms base
#print axioms fst
#print axioms snd
#print axioms in_standard
#print axioms marked
#print axioms route
end Restriction
end HigherReconstruction.PointRecovery.Morita.DGRight
end
