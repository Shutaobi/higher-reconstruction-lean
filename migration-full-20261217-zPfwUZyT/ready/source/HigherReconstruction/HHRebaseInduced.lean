import HigherReconstruction.HHRebaseScalar

/-!
# Invertible unary coefficient induces a unique algebra isomorphism

No prior identification of the two zero rings and no inverse array
are used in constructing φ.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


variable (a : Arrow M N) (c : Function.Bijective M.zeroCoordinates)
  (e : Function.Bijective N.zeroCoordinates) (iso : Function.Bijective (unary a.f))

theorem section_mem (x : R) : sectionZero M c x ∈ M.zeroLetters :=
  ((LinearEquiv.ofBijective M.zeroCoordinates c).symm x).property

include iso e in
theorem scalar_bijective : Function.Bijective (scalar a c) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h : unary a.f (sectionZero M c x) ∈ N.zeroLetters := by
      apply (N.mem_zeroLetters _).mpr
      intro b hb
      simpa only [add_zero] using (degree_zero a).pure
        ((M.mem_zeroLetters _).mp (section_mem c x)) b hb
    let v : N.zeroLetters := ⟨_,h⟩
    have hv : v = 0 := e.injective (hx.trans (map_zero N.zeroCoordinates).symm)
    have hz : sectionZero M c x = 0 := iso.injective
      ((congrArg Subtype.val hv).trans (map_zero (unary a.f)).symm)
    rw [← proj_section c x,hz,map_zero]
  · intro y
    obtain ⟨v,hv⟩ := e.surjective y
    obtain ⟨x,hx⟩ := iso.surjective v.val
    exact ⟨M.proj x, (scalar_project a c x).trans ((congrArg N.proj hx).trans hv)⟩

def induced (c : Function.Bijective M.zeroCoordinates) (e : Function.Bijective N.zeroCoordinates)
    (iso : Function.Bijective (unary a.f)) (m : ∀ b, M.m [b] = 0) (n : ∀ b, N.m [b] = 0) :
    R ≃ₐ[k] S :=
  AlgEquiv.ofBijective (scalarAlg a c m n) (scalar_bijective a c e iso)

variable (m : ∀ b, M.m [b] = 0) (n : ∀ b, N.m [b] = 0)

theorem induced_realizes : Realizes (induced a c e iso m n) M N a.f := by
  intro b _
  change N.proj (a.f [b]) = scalar a c (M.proj _)
  rw [scalar_project,unary_single]

theorem induced_unique (h : Realizes φ M N a.f) : induced a c e iso m n = φ :=
  realizes_unique (induced a c e iso m n) φ (induced_realizes a c e iso m n) h c

end HigherReconstruction.HHPrimitive.Rebase
