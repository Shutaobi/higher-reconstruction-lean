import HigherReconstruction.DiagonalEnhancementAction
import HigherReconstruction.DiagonalEnhancementRoute
import HigherReconstruction.DiagonalMoritaTransport

/-!
An identity class vanishes exactly when the corresponding class
vanishes along the actual H-zero matches and dg zigzags. This does
not classify objects as perfect or add a hypothesis to a route.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open DiagonalClasses (onH onH_bij)
universe u v w z
variable {k : Type u} [Field k]

namespace Table
variable {A : Type w} {B : Type z} {L : Table.{u,v,w} k A}
variable {M : Table.{u,v,z} k B} {a b : A}

private theorem Match.ident_zero_forward31 (m : L.Match a b) (ha : L.ident a = 0) :
    L.ident b = 0 := by
  have hf : onH (post a m.f) 0 (L.ident a) = degreeZero m.f :=
    (postH (W:=a) m.f (L.ident a)).trans (unitH (degreeZero m.f)).2
  rw [ha, map_zero] at hf
  have hg : onH (pre b m.g) 0 (degreeZero m.f) = L.ident b :=
    (preH (W:=b) m.g (degreeZero m.f)).trans m.fg
  rw [← hf, map_zero] at hg
  exact hg.symm

theorem Match.ident_zero_iff31 (m : L.Match a b) : L.ident a = 0 ↔ L.ident b = 0 :=
  ⟨m.ident_zero_forward31, m.rev.ident_zero_forward31⟩

theorem Embedding.ident_zero_iff31 (G : L.Embedding M) (a : A) :
    L.ident a = 0 ↔ M.ident (G.obj a) = 0 := by
  have hh : onH (G.arrow.f a a) 0 (L.ident a) = M.ident (G.obj a) := G.arrow.identity a
  constructor
  · intro hz
    rw [← hh, hz, map_zero]
  · intro hz
    apply (onH_bij (G.arrow.f a a) (G.arrow.quasi a a) 0).1
    rw [hh, hz, map_zero]
end Table

namespace Route
theorem carries_ident_zero_iff31 {C D : Category.{u,v,w} k} (r : Route C D) :
    ∀ {x y}, r.carries x y → (C.dg.ident x = 0 ↔ D.dg.ident y = 0) := by
  induction r with
  | forward G =>
    intro x y h
    obtain ⟨m⟩ := h
    exact (G.toEmbedding.ident_zero_iff31 x).trans m.ident_zero_iff31
  | symm r ih =>
    intro x y h
    exact (ih h).symm
  | trans r q ih iq =>
    intro x y h
    obtain ⟨z,hxz,hzy⟩ := h
    exact (ih hxz).trans (iq hzy)

#print axioms Table.Match.ident_zero_iff31
#print axioms Table.Embedding.ident_zero_iff31
#print axioms carries_ident_zero_iff31
end Route
end HigherReconstruction.PointRecovery.Morita
end
