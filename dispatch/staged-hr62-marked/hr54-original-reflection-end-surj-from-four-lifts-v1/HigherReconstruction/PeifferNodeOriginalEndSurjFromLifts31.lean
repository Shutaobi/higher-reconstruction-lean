import HigherReconstruction.PeifferNodeAuslander
import HigherReconstruction.PeifferNodeIdeal

/-! An explicit preimage criterion for the original reflection End.
The source need only supply lifts of base scalars, z, j(a), and j(b).
No surjectivity, presentation of the source, or geometry is assumed. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u w

attribute [local instance] Reflection.ownAlgebra

theorem originalReflectionEnd_surjective_of_generatorLift31
    {k S : Type u} [Field k] [CommRing S] [Algebra k S] [NeZero (2 : k)]
    (r : Reflection k S) (P : r.Axes) {B : Type w} [Ring B]
    (f : B →+* r.E) (sc : r.base → B) (zz aa bb : B)
    (hs : ∀ c : r.base, f (sc c) = r.j c.val)
    (hz : f zz = r.z) (ha : f aa = r.j r.a) (hb : f bb = r.j r.b) :
    Function.Surjective f := by
  have liftJ (x : S) : ∃ b : B, f b = r.j x := by
    obtain ⟨c,d,hcd⟩ := r.generators (r.minus x)
    have hodd : c.val * r.a + d.val * r.b = (r.minus x).val :=
      congrArg (fun t : r.anti => t.val) hcd
    have hx : (r.plus x).val + (c.val * r.a + d.val * r.b) = x := by
      rw [hodd]
      exact r.decompose x
    refine ⟨sc (r.plus x) + (sc c * aa + sc d * bb), ?_⟩
    calc
      _ = r.j (r.plus x).val + (r.j c.val * r.j r.a + r.j d.val * r.j r.b) := by
        rw [map_add, map_add, map_mul, map_mul, hs, hs, hs, ha, hb]
      _ = r.j ((r.plus x).val + (c.val * r.a + d.val * r.b)) := by
        rw [map_add, map_add, map_mul, map_mul]
      _ = r.j x := congrArg (fun v : S => r.j v) hx
  intro g
  obtain ⟨p,hp⟩ := Reflection.both_surj P g
  obtain ⟨a,ha'⟩ := liftJ p.1
  obtain ⟨b,hb'⟩ := liftJ p.2
  refine ⟨a + b * zz, ?_⟩
  calc
    f (a + b * zz) = r.j p.1 + r.j p.2 * r.z := by rw [map_add, map_mul, ha', hb', hz]
    _ = g := hp

#print axioms originalReflectionEnd_surjective_of_generatorLift31
end HigherReconstruction.ResidueDual.Node
end
