import HigherReconstruction.KMBridge

/-! Degree-zero naturality restricted to a pointed list of arrows of the same chosen route. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

open DiagonalClasses (cycles onCycles onH onH_cls cls cls_eq pick cls_pick)
variable {A} {B C : DiagonalDGA.Algebra.{u,u} k} {J : Type u}
  {S : Type v} {L N : Table.{u,u,v} k S} {x y : S}

variable {T : Type v} {P : Table.{u,u,v} k T}

def push (F : L.Embedding P) (x : S) (a : J → L.Hom x x 0) :
    J → P.Hom (F.obj x) (F.obj x) 0 := fun j => onH (F.arrow.f x x) 0 (a j)

theorem tracks_push (F : L.Embedding P) (x : S) (a : J → L.Hom x x 0) :
    Tracks (L.atLabel x) (P.atLabel (F.obj x)) a (push F x a) :=
  tracks_arrow F.arrow x a

/-- On each forward leg require a single H⁰ isomorphism of objects making all
the specified squares commute. No dg algebra map is assumed on the marked ends. -/
def OnArrows {J : Type u} : {G D : Morita.Category.{u,u,v} k} →
    Route G D → (x : G.Obj) → (y : D.Obj) →
    (J → G.dg.Hom x x 0) → (J → D.dg.Hom y y 0) → Prop
  | _,D,.forward F,x,y,a,b => ∃ m : D.dg.Match (F.obj x) y, ∀ j,
      Along m (push F.toEmbedding x a j) (b j)
  | _,_,.symm r,x,y,a,b => OnArrows r y x b a
  | _,_,.trans r s,x,y,a,b => ∃ z, ∃ c,
      OnArrows r x z a c ∧ OnArrows s z y c b

variable {G D : Morita.Category.{u,u,v} k}
  {r : Route G D} {p : G.Obj} {q : D.Obj} {a : J → G.dg.Hom p p 0} {b : J → D.dg.Hom q q 0}

theorem OnArrows.object (h : OnArrows r p q a b) : r.carries p q := by
  induction r with
  | forward F =>
    rw [OnArrows] at h
    exact ⟨h.choose⟩
  | symm r ih => exact ih h
  | trans r s ih jh =>
    rw [OnArrows] at h
    obtain ⟨z,c,hr,hs⟩ := h
    exact ⟨z,ih hr,jh hs⟩

theorem OnArrows.tracks (h : OnArrows r p q a b) :
    Tracks (G.dg.atLabel p) (D.dg.atLabel q) a b := by
  induction r with
  | forward F =>
    rw [OnArrows] at h
    obtain ⟨m,hm⟩ := h
    exact (tracks_push F.toEmbedding p a).trans (tracks_match m _ b hm)
  | symm r ih => exact (ih h).symm
  | trans r s ih jh =>
    rw [OnArrows] at h
    obtain ⟨z,c,hr,hs⟩ := h
    exact (ih hr).trans (jh hs)

#print axioms tracks_push
#print axioms OnArrows.object
#print axioms OnArrows.tracks

end HigherReconstruction.PointRecovery.Morita.Assemble
