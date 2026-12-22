import HigherReconstruction.DiagonalBRTVCarries
import HigherReconstruction.DiagonalBRTVGraded
import HigherReconstruction.DiagonalBRTVSlice
import HigherReconstruction.DiagonalBRTVKaroubi
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Table

/-- Replete closure of an object under graded retracts and ordinary
representable Yoneda cones inside the given dg enhancement. There
is no separately specified triangulation in this definition. -/
inductive Hull (L : Table.{u,v,w} k S) (K : S) : S → Prop
  | base : Hull L K K
  | summand {X Y : S} {n : ℤ} (e : L.GrSplit X Y n) (h : Hull L K Y) : Hull L K X
  | cone {X Y Z : S} (e : L.IsCone X Y Z) (x : Hull L K X) (y : Hull L K Y) : Hull L K Z

variable {L : Table.{u,v,w} k S} {K : S}

theorem Hull.replete {X Y : S} (m : L.Match X Y) (h : L.Hull K X) : L.Hull K Y :=
  .summand (n:=0) ⟨degreeZero m.g,degreeZero m.f,m.fg⟩ h

theorem Hull.closed (h : Karoubi.closed L) (K : S) :
    Karoubi.closed (L.full (fun x : Subtype (L.Hull K) => x.val)) := by
  intro x e he
  obtain ⟨y,i,p,hi,hp⟩ := h x.val e he
  exact ⟨⟨y,.summand (n:=0) ⟨i,p,hi⟩ x.property⟩,i,p,hi,hp⟩

#print axioms Hull.replete
#print axioms Hull.closed
end Table

def Category.hull (C : Category.{u,v,w} k) (K : C.Obj) :=
  Slice.cut C (C.dg.Hull K)

namespace Route
variable {C D : Category.{u,v,w} k} (r : Route C D)
    {K X : C.Obj} {T A : D.Obj}

/-- Apply the *same* dg zigzag and the *same* two matched pairs
through each inductive cone or retract. -/
theorem into_hull (hk : r.carries K T) (hx : r.carries X A)
    (h : C.dg.Hull K X) : D.dg.Hull T A := by
  induction h generalizing A with
  | base =>
    exact .summand ((r.graded hx hk 0).mp (Table.GrSplit.self _ _)) .base
  | @summand X Y n e h ih =>
    obtain ⟨B,hy⟩ := r.total.1 Y
    exact .summand ((r.graded hx hy n).mp e) (ih hy)
  | @cone X Y Z e x y ih jh =>
    obtain ⟨B,hb⟩ := r.total.1 X
    obtain ⟨E,he⟩ := r.total.1 Y
    exact .cone ((r.cone hb he hx).mp e) (ih hb) (jh he)

theorem hull_iff (hk : r.carries K T) (hx : r.carries X A) :
    C.dg.Hull K X ↔ D.dg.Hull T A :=
  ⟨r.into_hull hk hx,r.symm.into_hull hk hx⟩

theorem on_hull (hk : r.carries K T) :
    Nonempty (Route (C.hull K) (D.hull T)) :=
  Slice.restrict r _ _ (fun _ _ h => r.hull_iff hk h)

#print axioms hull_iff
#print axioms on_hull
end Route
end HigherReconstruction.PointRecovery.Morita
end
