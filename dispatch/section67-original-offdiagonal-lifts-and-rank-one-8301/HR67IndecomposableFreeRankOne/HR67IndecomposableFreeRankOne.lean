import HigherReconstruction.NBSplit
import HigherReconstruction.PeifferNodeBasic

/-! A nonzero indecomposable free module has a genuine rank-one
equivalence. Selecting one basis element produces the literal
coordinate split; no finite-rank or local hypothesis is needed. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

universe u
variable {R M : Type u} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]

theorem indecomp_free_nonempty_rankOne (h : Indecomp R M) [Module.Free R M] :
    Nonempty (R ≃ₗ[R] M) := by
  letI : Nontrivial M := h.1
  let b := Module.Free.chooseBasis R M
  have hBasis : Nonempty (Module.Free.ChooseBasisIndex R M) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    by_contra hn
    apply hx
    apply b.repr.injective
    ext i
    exact (hn ⟨i⟩).elim
  let i := hBasis.some
  let p := b.coord i
  have hp : p (b i) = 1 := by
    change b.coord i (b i) = 1
    rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same]
  let E := HigherReconstruction.FiniteQuotient.Recognition.split p (b i) hp
  rcases h.2 R (LinearMap.ker p) E with hR | hK
  · exact (zero_ne_one (hR.elim (0 : R) 1)).elim
  · have hb : Function.Bijective p := by
      constructor
      · intro x y hxy
        exact E.injective (Prod.ext hxy (hK.elim _ _))
      · intro r
        exact ⟨r • b i, by rw [map_smul, hp, smul_eq_mul, mul_one]⟩
    exact ⟨(LinearEquiv.ofBijective p hb).symm⟩

#print axioms indecomp_free_nonempty_rankOne
end HigherReconstruction.ResidueDual.Node
end
