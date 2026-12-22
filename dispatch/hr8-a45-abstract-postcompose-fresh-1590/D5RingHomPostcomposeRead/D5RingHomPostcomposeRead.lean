import Mathlib.Algebra.Ring.Hom.Defs

/-! Composition and evaluation of a ring square, proved before specializing to deep quotients. -/

namespace HigherReconstruction
universe u

theorem d5PostcomposeSquareRead {A B E N R L : Type u}
    [NonAssocSemiring A] [NonAssocSemiring B] [NonAssocSemiring E]
    [NonAssocSemiring N] [NonAssocSemiring R] [NonAssocSemiring L]
    (b : A →+* B) (e : B →+* E) (f : E →+* R) (t : A →+* N)
    (s : N →+* R) (g : R →+* L)
    (hs : s.comp t = f.comp (e.comp b)) (a : A) :
    ((g.comp f).comp e) (b a) = (g.comp s) (t a) :=
  congrArg (fun k : A →+* L => k a)
    ((RingHom.comp_assoc b e (g.comp f)).trans
      ((RingHom.comp_assoc (e.comp b) f g).trans
        ((congrArg (fun k : A →+* R => g.comp k) hs.symm).trans
          (RingHom.comp_assoc t s g).symm)))

#print axioms d5PostcomposeSquareRead

end HigherReconstruction
