import HigherReconstruction.HHCOSSpanPath

/-! # The strict span realizes every unary coefficient on cohomology -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.HHBarMap HigherReconstruction.HHArityCone Rebase
universe u
variable {k R S Q Q' I J A B : Type u} [Field k]
  [Ring R] [Ring S] [Algebra k R] [Algebra k S]
  [Ring Q] [Ring Q'] [Algebra k Q] [Algebra k Q']
  {U : Model k I R} {V : Model k J S} {M : Model k A R} {N : Model k B S}
  {P : DGSide U Q} {P' : DGSide V Q'} {φ : R ≃ₐ[k] S}
  (s : Transition M U) (t : Transition N V)
  (m : ∀ i, M.m [i] = 0) (n : ∀ j, N.m [j] = 0)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U s.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary V t.amap)))

set_option maxHeartbeats 410000 in
include qi qi' in
theorem strictify_classes (co : Function.Bijective M.zeroCoordinates)
    (co' : Function.Bijective N.zeroCoordinates) (cos : HasEnvelope M m) (F : Iso φ M N) :
    ∃ X : Span φ P P', ∀ q (x : Top k M.g q),
      classes (taylor P' t) n q (topUnary q F.gr x) =
        X.zigzag.equiv (q+1) (classes (taylor P s) m q x) := by
  obtain ⟨E⟩ := cos
  obtain ⟨f,g,ef,eg,qf,qg,h⟩ := realize (P₁:=P) (P₂:=P') s t qi qi' m n E F
  let X : Span φ P P' := ⟨E.D,f,g,qf,qg,
    HHSemi.presents_minimal P s (Cut.minUnary m) qi co,
    HHSemi.presents_minimal P' t (Cut.minUnary n) qi' co',h⟩
  refine ⟨X,?_⟩
  intro q x
  have c := X.zigzag_left (q+1) (classes E.morphism m q x)
  change X.zigzag.equiv (q+1) (f.onH (q+1) (classes E.morphism m q x)) =
      g.onH (q+1) (classes E.morphism m q x) at c
  rw [adjoint_class E (taylor P s) f ef,adjoint_class E (composite_taylor P' t F) g eg,
    composite_class P' t F m n] at c
  exact c.symm

#print axioms strictify_classes
end HigherReconstruction.HHPrimitive.COS

