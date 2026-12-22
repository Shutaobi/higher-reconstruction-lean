import HigherReconstruction.HHPeriodGenerator

/-!
# Applying a comparison after changing the source by an equivalence

Periodicity is transported to a chosen preimage of the *second* free
object, not attributed to the image of the first free object. Eventual
Hom comparison is available on every perfect pair. Centrality of the
unit on arbitrary perfect objects is neither available nor required.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat.Functor
variable {O : Type v} {U : Type w} {C : Cat.{u} O} {D : Cat.{u} U} {f : O → U}
  (F : Functor C D f) {X Y Z T : O}

variable {I : Type z} {K : Cat.{u} I} {g : U → I} (G : Functor D K g)

def follow : Functor C K (g ∘ f) where
  map := G.map.comp F.map
  grade h := G.grade (F.grade h)
  one A := (congrArg G.map (F.one A)).trans (G.one _)
  mul a b := (congrArg G.map (F.mul a b)).trans (G.mul _ _)
  tri h := G.tri (F.tri h)

theorem follow_map (a : C.Hom X Y) : (F.follow G).map a = G.map (F.map a) := rfl

theorem follow_bijective {i : ℤ} (a : Function.Bijective (F.atDeg X Y i))
    (b : Function.Bijective (G.atDeg (f X) (f Y) i)) :
    Function.Bijective ((F.follow G).atDeg X Y i) := b.comp a

variable {F G}

theorem Equivalence.follow (e : F.Equivalence) (l : G.Equivalence) :
    (F.follow G).Equivalence := by
  refine ⟨fun X Y i => F.follow_bijective G (e.1 X Y i) (l.1 _ _ i),?_⟩
  intro Z
  obtain ⟨Y,⟨a⟩⟩ := l.2 Z
  obtain ⟨X,⟨b⟩⟩ := e.2 Y
  exact ⟨X,⟨(G.iso b).comp a (by omega)⟩⟩

theorem Tail.transport_at {Y : U} (h : G.Tail Y)
    (e : F.Equivalence) (cones : C.Cones) (fill : D.Fill)
    (p : D.Iso (f X) Y 0) : (F.follow G).Tail X := by
  refine ⟨e.generator cones fill h.source p,h.target.replace (G.iso p),?_,?_⟩
  · obtain ⟨N,t⟩ := h.pairs (f X) (f X)
    exact ⟨N,fun i hi => F.follow_bijective G (e.1 X X i) (t i hi)⟩
  · obtain ⟨s,hs,⟨u⟩⟩ := h.period
    exact ⟨s,hs,⟨((G.iso p).comp u (show 0+s=s by omega)).comp (G.iso p).symm (by omega)⟩⟩

theorem Tail.transport {Y : U} (h : G.Tail Y)
    (e : F.Equivalence) (cones : C.Cones) (fill : D.Fill) :
    ∃ X : O, Nonempty (D.Iso (f X) Y 0) ∧ (F.follow G).Tail X := by
  obtain ⟨X,⟨p⟩⟩ := e.2 Y
  exact ⟨X,⟨p⟩,h.transport_at e cones fill p⟩

end Cat.Functor

end HigherReconstruction.Periodic
