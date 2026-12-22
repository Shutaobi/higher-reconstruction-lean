import HigherReconstruction.DiagonalBRTVPeriod
import HigherReconstruction.DiagonalBRTVShift
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Slice
open HigherReconstruction.Periodic (Cat)
variable {A : Type u} [CommRing A] {p : Periodic A}
    {φ : k →+* A} {U V K : Probe A p} {O : Type (u+1)}
    {L : Cat.{u} O} [Cat.Enriched k L] {B : Cat.DG k L} {X Y Z T : O}
    {r : Route (factors p φ) B.world.enhancement} {P : O → Prop}
set_option maxRecDepth 4500

/-- The concrete triangle compatibility of the chosen pretriangulated
enhancements.  The chain/graded data of Cat.DG alone say *nothing*
about the independent field Dist. In our matrix convention the join
of a closed degree-one map U → V is the cone of U[-1] → V. Conversely
ordinary cones of X → Y use the extension of X[1] by Y.

These are assertions about cones and isomorphisms in the full
categories.  Neither assertion mentions the point or its support. -/
structure ExactTriangles (r : Route (factors p φ) B.world.enhancement) : Prop where
  sends {U V : Probe A p} {X Y Z : O} (e : Cones.Extension U V) :
    r.carries (U.shift (-1)) X → r.carries V Y → r.carries e.join Z →
      ∃ (a : L.Hom X Y) (b : L.Hom Y Z) (c : L.Hom Z X), L.Triangle a b c
  lifts {U V : Probe A p} {X Y Z : O}
    {a : L.Hom X Y} {b : L.Hom Y Z} {c : L.Hom Z X} :
    L.Triangle a b c → r.carries U X → r.carries V Y →
      ∃ e : Cones.Extension (U.shift 1) V, r.carries e.join Z

/-- This part uses no triangulation input, just the two-object
restriction and composition on actual graded cohomology. -/
theorem gr_iff (hx : r.carries U X) (hy : r.carries V Y) (n : ℤ) :
    (factors p φ).dg.GrSplit U V n ↔
      ∃ a ∈ L.W X Y n, ∃ b ∈ L.W Y X (-n), L.mul a b = L.one X :=
  (r.graded hx hy n).trans (B.gr_split X Y n)

theorem stable (t : L.Thick P) (hx : r.carries U X) (hy : r.carries V Y)
    (e : (factors p φ).dg.GrSplit U V n) (py : P Y) : P X := by
  obtain ⟨_,ha,_,hb,h⟩ := (gr_iff hx hy n).mp e
  exact t.split ha hb h py

theorem same (hx : r.carries U X) (hy : r.carries V X)
    (h : Cones.Thick φ K V) : Cones.Thick φ K U :=
  thick_of_gr φ ((r.graded hx hy 0).mpr (Table.GrSplit.self _ _)) h

#print axioms gr_iff
#print axioms stable
#print axioms same
end Slice
end HigherReconstruction.PointRecovery.Morita
end
