import HigherReconstruction.NRCarry

/-!
# A localizable path on the same endpoints

The auxiliary generator y is used only to construct the intermediate
Keller leg. The right regular generator y₀ is still the one used on
the outgoing endpoint; no equality between them is needed.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HHPrimitive.COS
universe u v
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 210000
variable {k : Type u} [Field k] {X Y : World.{u,v} k}
    (K : Perfect.{u,v} k) (a : DG.Model X.B) (b : DG.Model Y.B)
    {x : X.O} {y₀ : Y.O}
    (c : X.B.ConeConvention) (d : Y.B.ConeConvention)
    (g : X.G.Generator x) (j : Y.G.Generator y₀)
    (s : K.Keller a x) (t : K.Keller b y₀)
    {A B : AlgebraDG k}
    (u₀ : Edge A (X.B.endDG x)) (v₀ : Edge B (Y.B.endDG y₀))

namespace Perfect

include c d g s in
theorem replace_on (p : Path X Y)
    (hy : ∀ y : Y.O, p.route.carries x y → K.Keller b y) :
    ∃ y : Y.O, p.route.carries x y ∧ Y.G.Generator y ∧
      ∃ q : Path X Y, q.Models a b := by
  obtain ⟨y,carry,gen,⟨z⟩⟩ := p.transport_regular c d g
  obtain ⟨q,hq⟩ := K.between s (hy y carry) g gen (Zigzag.nil _) (Zigzag.nil _) z
  exact ⟨y,carry,gen,q,hq⟩

include c d g j s t u₀ v₀ in
theorem replace_regular (p : Path (K.perf A) (K.perf B))
    (hy : ∀ y : Y.O, K.Keller b y) :
    ∃ q : Path (K.perf A) (K.perf B), q.Models (K.model A) (K.model B) := by
  obtain ⟨l,h⟩ := K.identify s g ((Zigzag.nil A).fwd u₀)
  obtain ⟨r,e⟩ := K.identify t j ((Zigzag.nil B).fwd v₀)
  let w : Path X Y := (l.comp p).comp r.symm
  obtain ⟨_,_,_,q,hq⟩ := K.replace_on a b c d g s w (fun y _ => hy y)
  exact ⟨(l.symm.comp q).comp r,b,⟨a,h,hq⟩,e⟩

end Perfect
end HigherReconstruction.Periodic.Cat
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.Periodic.Cat.Perfect.replace_on
#print axioms HigherReconstruction.Periodic.Cat.Perfect.replace_regular
