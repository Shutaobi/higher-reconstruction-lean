import HigherReconstruction.DiagonalBRTVDetectCone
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
variable {L M : Table.{u,v,w} k S} {X Y Z T : S}
open ConeTransport

/-- The finite closure defining a perfect presentation: representables,
graded retracts and cones. It is not essential surjectivity. -/
inductive Span (L : Table.{u,v,w} k S) {J : Type w} (ι : J → S) : S → Prop
  | base (j : J) : Span L ι (ι j)
  | summand {X Y : S} {n : ℤ} (e : L.GrSplit X Y n) (h : Span L ι Y) : Span L ι X
  | cone {X Y Z : S} (e : L.IsCone X Y Z) (x : Span L ι X) (y : Span L ι Y) : Span L ι Z

namespace Span
variable {J : Type w} {ι : J → S}

theorem vanish (h : L.Span ι Z) (ha : ∀ j, Acyclic (L.hom (ι j) T)) :
    Acyclic (L.hom Z T) := by
  induction h with
  | base j => exact ha j
  | summand e _ ih => exact Detection.summand e ih
  | cone e _ _ ih jh =>
    obtain ⟨c,hc⟩ := e
    exact c.detect hc ih jh

/-- All shifts are tested, not just H⁰. Detection uses a fixed cone
of the very map being tested, and the preceding contravariant lemma. -/
theorem quasi (q : L.Cones) (a : L.ZMap X Y 0)
    (h : L.Span ι Z) (ha : ∀ j, Quasi (post (ι j) a)) :
    Quasi (post Z a) := by
  obtain ⟨W,c,rfl,hc⟩ := q X Y a
  have p : ∀ j, Acyclic (L.hom (ι j) W) :=
    fun j => (acyclic_cone _ (ha j)).of_quasi _ (hc (ι j))
  exact quasi_of_acyclic _ ((h.vanish p).pull _ (hc Z))

theorem detect (q : L.Cones) (gen : ∀ Z, L.Span ι Z) (a : L.ZMap X Y 0)
    (ha : ∀ j, Quasi (post (ι j) a)) : Nonempty (L.Match X Y) :=
  post_match a (fun Z => (gen Z).quasi q a ha)

#print axioms vanish
#print axioms quasi
#print axioms detect
end Span
end Table
end HigherReconstruction.PointRecovery.Morita
end
