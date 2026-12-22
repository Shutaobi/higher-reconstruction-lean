import HigherReconstruction.HHPeriodMorita

/-!
# Proposition 4.2 along arbitrary enhanced Morita zigzags

The two derived quotients and periodic dg algebras can use different
models; even the intermediate perfect categories may use different
quotient and completion constructions. The support-restriction,
stabilization and fixed-dimension conclusions are separate.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat.DG
open HHPrimitive.COS
variable {O U O' U' : Type v} {C : Cat.{u} O} {D : Cat.{u} U}
  {C' : Cat.{u} O'} {D' : Cat.{u} U'}
  {f : O → U} {f' : O' → U'} {Q : O} {Q' : O'}
  {F : Functor C D f} {F' : Functor C' D' f'}
  {k : Type u} [Field k] [Enriched k C] [Enriched k D] [Enriched k C'] [Enriched k D']
  {A : DG k C} {A' : DG k C'} {L : DG k D} {L' : DG k D'}
  {a : Model A} {a' : Model A'}

namespace Model

variable {R R' : Type u} [CommRing R] [Algebra k R] [IsNoetherianRing R] [IsLocalRing R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
  [CommRing R'] [Algebra k R'] [IsNoetherianRing R'] [IsLocalRing R']
  [FiniteDimensional k (R' ⧸ IsLocalRing.maximalIdeal R')]
  {ρ : Rep k R U} {ρ' : Rep k R' U'} {κ : U} {κ' : U'}

theorem supported
    {B S B' S' : AlgebraDG k} {b : Booth B S} {b' : Booth B' S'} {M : U} {M' : U'}
    (t : Presentation b A L F Q M) (t' : Presentation b' A' L' F' Q' M')
    (w : PeriodUnit S (-2)) (w' : PeriodUnit S' (-2))
    (u : a.Target L (f Q)) (u' : a'.Target L' (f' Q'))
    (p : Path A.world A'.world) (h : p.Models a a')
    (g : ρ.Geometry D κ) (g' : ρ'.Geometry D' κ')
    (non : ¬ Module.Free R (ρ.T M)) (non' : ¬ Module.Free R' (ρ'.T M')) :
    Nonempty (Path a.Z.finite (L.full (D.thickOf κ)).world) ∧
    Nonempty (Path a.Z.finite (L'.full (D'.thickOf κ')).world) ∧
    Nonempty (Path (L.full (D.thickOf κ)).world (L'.full (D'.thickOf κ')).world) := by
  obtain ⟨⟨e⟩,⟨e'⟩⟩ := common (t.action w) (t'.action w') u u' p h
  let z := e.finite.comp (g.nested L (Rep.nonfree_iso g.order t.iso non))
  let z' := e'.finite.comp (g'.nested L' (Rep.nonfree_iso g'.order t'.iso non'))
  exact ⟨⟨z⟩,⟨z'⟩,⟨z.symm.comp z'⟩⟩

end Model

variable {R₁ R₂ : ℕ → Type u}
  [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)]
  [∀ n, Algebra k (R₁ n)] [∀ n, Algebra k (R₂ n)]
  [IsNoetherianRing (R₁ 0)] [IsLocalRing (R₁ 0)]
  [FiniteDimensional k ((R₁ 0) ⧸ IsLocalRing.maximalIdeal (R₁ 0))]
  [IsNoetherianRing (R₂ 0)] [IsLocalRing (R₂ 0)]
  [FiniteDimensional k ((R₂ 0) ⧸ IsLocalRing.maximalIdeal (R₂ 0))]
  {ρ : Rep k (R₁ 0) U} {ρ' : Rep k (R₂ 0) U'} {κ : U} {κ' : U'}
  {s t : Spine.Split}

theorem determination
    {B S B' S' : AlgebraDG k} {b : Booth B S} {b' : Booth B' S'} {M : U} {M' : U'}
    (r : Presentation b A L F Q M) (r' : Presentation b' A' L' F' Q' M')
    (w : PeriodUnit S (-2)) (w' : PeriodUnit S' (-2))
    (u : a.Target L (f Q)) (u' : a'.Target L' (f' Q'))
    (p : Path A.world A'.world) (h : p.Models a a')
    (g : ρ.Geometry D κ) (g' : ρ'.Geometry D' κ')
    (non : ¬ Module.Free (R₁ 0) (ρ.T M)) (non' : ¬ Module.Free (R₂ 0) (ρ'.T M'))
    (two : SectionTwo R₁ R₂ s t L L' κ κ') :
    Nonempty (Path (L.full (D.thickOf κ)).world (L'.full (D'.thickOf κ')).world) ∧
    Spine.StableIso k R₁ R₂ s t ∧
    (s.dim = t.dim → Nonempty (R₁ 0 ≃ₐ[k] R₂ 0)) := by
  obtain ⟨_,_,result⟩ := Model.supported r r' w w' u u' p h g g' non non'
  let c := two.classify g g'
  obtain ⟨h₁,h₂,_⟩ := Spine.theorem_2_1 c
  exact ⟨result,h₂.mp (h₁.mp result),fun dim => Spine.fixed_dimension c dim result⟩

end Cat.DG

end HigherReconstruction.Periodic
