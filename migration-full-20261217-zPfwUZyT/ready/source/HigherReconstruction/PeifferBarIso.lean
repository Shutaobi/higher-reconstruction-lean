import HigherReconstruction.PeifferBarEquation

/-!
# The fixed-label first-stage criterion is an actual bar isomorphism criterion

In both directions the algebra isomorphism is the *specified* φ.  The
scalar-endomorphism and semilocal hypotheses enter only in passing to the
cyclic modules, not in passing between bar and two-term presentations.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]


open TwoTerm
open HigherReconstruction.HHPrimitive.Rebase
namespace Fixed
variable {A B M N C D : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {x : a.cycles} {y : b.cycles}
  {P : Chart k A M} {Q : Chart k B N} {φ : A ≃ₐ[k] B}
  (e : Iso φ (source P a x) (source Q b y))


theorem lift_first (P : Chart k A M) (Q : Chart k B N) (f : FixedPhi.FirstIso x y) :
    ∃ i : Iso f.h0 (source P a x) (source Q b y), i.f = (arrow P Q f).f :=
  promote f.h0 (arrow P Q f) rfl (bijective P Q f) (real P Q f)

theorem first_iff (P : Chart k A M) (Q : Chart k B N) (φ : A ≃ₐ[k] B)
    (x : a.cycles) (y : b.cycles) :
    (∃ f : FixedPhi.FirstIso x y, f.h0 = φ) ↔ Nonempty (Iso φ (source P a x) (source Q b y)) := by
  constructor
  · rintro ⟨f,rfl⟩
    obtain ⟨i,_⟩ := lift_first P Q f
    exact ⟨i⟩
  · rintro ⟨i⟩
    exact ⟨ofIso i,rfl⟩

theorem fixed_criterion (P : Chart k A M) (Q : Chart k B N)
    [Finite (MaximalSpectrum D)] (h : FixedPhi.EndScalars b)
    (t : FixedPhi.Change a b φ) (x : a.cycles) (y : b.cycles) :
    Nonempty (Iso φ (source P a x) (source Q b y)) ↔
      t.transportEquiv '' FixedPhi.cyclic C (a.kappa x) = FixedPhi.cyclic D (b.kappa y) :=
  (first_iff P Q φ x y).symm.trans (FixedPhi.first_criterion h t x y)

theorem odd_exact (m : M) :
    (Decode.first P Q e.f (0,m)).2 = (ofIso e).unary.e m := rfl

#print axioms lift_first
#print axioms first_iff
#print axioms fixed_criterion
#print axioms odd_exact
end Fixed
end HigherReconstruction.PeifferBar

