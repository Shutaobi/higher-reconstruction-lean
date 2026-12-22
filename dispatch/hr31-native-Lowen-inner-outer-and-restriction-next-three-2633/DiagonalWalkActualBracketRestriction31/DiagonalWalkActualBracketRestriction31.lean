import HigherReconstruction.DiagonalWalkActualUnit31
import HigherReconstruction.DiagonalWalkStrictBraceRestriction31

/-! The exact Gerstenhaber comparison with the native Walk convention.
A cohomology bracket is permitted only once its representatives are
literally the original first-brace commutators on every word. The
literal strict restriction then preserves that bracket without an
extra compatibility axiom. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {A : L.Embedding M}
variable {p q : ℤ}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 145000

/-- The exact published cochain bracket input. It is neither an
arbitrary class operation nor a statement about density/quasi-equivalence.
Its real cochain identification is required in every degree and arity. -/
structure ActualWalkBracket31 (L : Table.{u,max u v,w} k S) where
  run : ∀ p q : ℤ, H (actualWalkHochschild31 L) (p+1) →
    H (actualWalkHochschild31 L) (q+1) → H (actualWalkHochschild31 L) (p+q+1)
  rep : ∀ (p q : ℤ) (c : Cycle L (p+1)) (d : Cycle L (q+1)),
    ∃ e : Cycle L (p+q+1),
      (∀ {x y n} (w : Walk L x y) (h : w.deg+(p+q+1)=n),
        e.terms w h = commutator c.terms d.terms w h) ∧
      actualWalkClass31 e = run p q (actualWalkClass31 c) (actualWalkClass31 d)

namespace ActualWalkBracket31
variable (P : ActualWalkBracket31 L)

theorem class_of (c : Cycle L (p+1)) (d : Cycle L (q+1)) (e : Cycle L (p+q+1))
    (h : ∀ {x y n} (w : Walk L x y) (h : w.deg+(p+q+1)=n),
      e.terms w h = commutator c.terms d.terms w h) :
    actualWalkClass31 e = P.run p q (actualWalkClass31 c) (actualWalkClass31 d) := by
  obtain ⟨g,hg,he⟩ := P.rep p q c d
  have h₀ : @e.terms = @g.terms := by
    funext x y n a hi
    exact (h a hi).trans (hg a hi).symm
  have ext {e g : Cycle L (p+q+1)} (h : @e.terms = @g.terms) : e=g := by
    cases e
    cases g
    congr
  exact (congrArg actualWalkClass31 (ext h₀)).trans he
end ActualWalkBracket31

theorem actualWalkPullH31_bracket (P : ActualWalkBracket31 L) (Q : ActualWalkBracket31 M)
    (t : Total A) (x : H (actualWalkHochschild31 M) (p+1)) (y : H (actualWalkHochschild31 M) (q+1)) :
    actualWalkPullH31 t (p+q+1) (Q.run p q x y) =
      P.run p q (actualWalkPullH31 t (p+1) x) (actualWalkPullH31 t (q+1) y) := by
  obtain ⟨c,rfl⟩ := actualWalkClass31_surjective x
  obtain ⟨d,rfl⟩ := actualWalkClass31_surjective y
  obtain ⟨e,he,hr⟩ := Q.rep p q c d
  rw [← hr,actualWalkPullH31_literal,actualWalkPullH31_literal,actualWalkPullH31_literal]
  apply P.class_of
  intro x y n w h
  apply (t x y n).injective
  have hA := Cycle.restrict_eq t e w h
  have hG := Fits.map_commutator31 (Cycle.restrict_eq t c) (Cycle.restrict_eq t d) w h
  exact hA.trans ((he (w.map A) (by rw [deg_map]; exact h)).trans hG.symm)

#print axioms ActualWalkBracket31.class_of
#print axioms actualWalkPullH31_bracket
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
