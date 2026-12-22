import HigherReconstruction.KGEnd
import HigherReconstruction.DiagonalBRTVThickIff
import HigherReconstruction.DiagonalPeriodRoute
import HigherReconstruction.PeifferPerfectPath

/-!
# §4.1. Carry just the generator through a dg path

Only the two chosen endpoint triangulations must agree with their
actual raw dg Yoneda cones. No distinguished triangles are chosen at
intermediate vertices. In particular no localization of an arbitrary
intermediate Dist table is presumed.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open PointRecovery.Morita HHPrimitive.COS
universe u v
set_option maxHeartbeats 1750000
set_option maxRecDepth 12500
set_option synthInstance.maxHeartbeats 180000
variable {k : Type u} [Field k] {X Y : World.{u,v} k}
  {x : X.O} {y : Y.O} (c : X.B.ConeConvention) (d : Y.B.ConeConvention)
  (g : X.G.Generator x) (p : Path X Y)

namespace Path

include c d g in
theorem marked_generator (t : p.route.carries x y) : Y.G.Generator y := by
  intro P closed hy b
  obtain ⟨a,s⟩ := p.route.total.2 b
  have l : X.G.thickOf x a := fun V hv hx => g V hv hx a
  have z := (p.route.hull_iff t s).mp ((c.hull_iff x a).mpr l)
  exact (d.hull_iff y b).mp z P closed hy

theorem marked_end (t : p.route.carries x y) :
    Nonempty (Zigzag (X.B.endDG x) (Y.B.endDG y)) :=
  Assemble.atObject Y y p.route t (Assemble.evaluated X x) (Assemble.evaluated_test X x)

include c d g in
theorem transport_regular :
    ∃ y : Y.O, p.route.carries x y ∧ Y.G.Generator y ∧
      Nonempty (Zigzag (X.B.endDG x) (Y.B.endDG y)) := by
  obtain ⟨y,t⟩ := p.route.total.1 x
  exact ⟨y,t,p.marked_generator c d g t,p.marked_end t⟩

end Path
end HigherReconstruction.Periodic.Cat
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.Periodic.Cat.Path.marked_generator
#print axioms HigherReconstruction.Periodic.Cat.Path.marked_end
#print axioms HigherReconstruction.Periodic.Cat.Path.transport_regular
