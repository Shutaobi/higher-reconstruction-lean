import HigherReconstruction.HHBarComparePath
import HigherReconstruction.PeifferBarPromote
import HigherReconstruction.HHCOSSpanClasses

/-!
# Arbitrary dg paths over a fixed φ and actual minimal isomorphisms

No strictification assumption in the path-to-minimal direction. Only
the opposite direction uses the external enveloping adjunction.
-/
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

include qi qi' in
theorem collapse_over (p : Zigzag (side P) (side P'))
    (over : ∀ h, project P' (p.equiv 0 h) = φ (project P h)) :
    ∃ F : Iso φ M N, ∀ q (x : Top k M.g q),
      classes (taylor P' t) n q (topUnary q F.gr x) =
        p.equiv (q+1) (classes (taylor P s) m q x) := by
  obtain ⟨a,z,bj,h⟩ := compare_path p (taylor P s) (taylor P' t) m n
    (classes_bijective P s m qi) (classes_bijective P' t n qi')
  obtain ⟨F,hF⟩ := PeifferBar.Fixed.promote_path φ a P P' s t m n p over z bj h
  refine ⟨F,?_⟩
  intro q x
  have eq : topUnary q F.gr x = topUnary q a.grade x := by
    apply Subtype.ext
    change unary F.f x.val = unary a.f x.val
    rw [hF]
  rw [eq]
  exact h q x

include qi qi' m n in
theorem Over.toIso (h : Over φ P P') : Nonempty (Iso φ M N) := by
  obtain ⟨p,over⟩ := h
  obtain ⟨F,_⟩ := collapse_over s t m n qi qi' p over
  exact ⟨F⟩

include qi qi' n in
theorem over_iff (co : Function.Bijective M.zeroCoordinates)
    (co' : Function.Bijective N.zeroCoordinates) (cos : HasEnvelope M m) :
    Over φ P P' ↔ Nonempty (Iso φ M N) := by
  constructor
  · exact Over.toIso s t m n qi qi'
  · rintro ⟨F⟩
    obtain ⟨X⟩ := strictify (P₁:=P) (P₂:=P') s t qi qi' m n co co' cos F
    exact X.over

#print axioms collapse_over
#print axioms over_iff
end HigherReconstruction.HHPrimitive.COS

