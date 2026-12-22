import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31
import HigherReconstruction.DiagonalEnhancementHom

/-! A strict chain functor acts on the *actual* graded cohomology
composition and unit; no quasi-isomorphism hypothesis is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cls exacts onH onH_cls)
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {G : S → T}
variable (f : StrictConeFunctor31 L M G)

theorem StrictConeFunctor31.onHComp31 {A B C : S} {p q n : ℤ} (e : p+q=n)
    (x : L.Hom B C p) (y : L.Hom A B q) :
    onH (f.map A C) n (L.comp e x y) =
      M.comp e (onH (f.map B C) p x) (onH (f.map A B) q y) := by
  obtain ⟨x,rfl⟩ := (exacts (L.hom B C) p).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (L.hom A B) q).mkQ_surjective y
  simp only [Table.comp_cls,onH_cls]
  exact congrArg (cls (M.hom (G A) (G C)) n) (Subtype.ext (f.comp e x.val y.val))

theorem StrictConeFunctor31.onHUnit31 (A : S) : onH (f.map A A) 0 (L.ident A) = M.ident (G A) := by
  change onH (f.map A A) 0 (cls (L.hom A A) 0 ⟨L.id A,L.closed A⟩) =
    cls (M.hom (G A) (G A)) 0 ⟨M.id (G A),M.closed (G A)⟩
  rw [onH_cls]
  exact congrArg (cls (M.hom (G A) (G A)) 0) (Subtype.ext (f.unit A))

#print axioms StrictConeFunctor31.onHComp31
#print axioms StrictConeFunctor31.onHUnit31
end HigherReconstruction.PointRecovery.Morita.Table
end
