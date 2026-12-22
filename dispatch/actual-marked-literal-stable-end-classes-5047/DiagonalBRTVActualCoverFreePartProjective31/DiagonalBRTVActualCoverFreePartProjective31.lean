import HigherReconstruction.HHPeriodStable
import HigherReconstruction.DiagonalBRTVCoh

/-! Compare the free-factor submodule of the actual cover with
the finite projective factorization used by the literal Coker kernel.
The same factor is used after lifting its identity through its
finite free cover. No projective/free equality of chosen modules. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Periodic
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : Support.Cover R M)

theorem cover_freePart_iff_finite_projective31 (a : M →ₗ[R] M) :
    a ∈ c.freePart ↔ ∃ N : Coh R, Module.Projective R N.M ∧
      ∃ (i : M →ₗ[R] N.M) (p : N.M →ₗ[R] M), a = p.comp i := by
  constructor
  · intro h
    obtain ⟨n,i,p,e⟩ := (c.through a).mp h
    let N : Coh R := { M := Fin n → R }
    exact ⟨N, inferInstanceAs (Module.Projective R (Fin n → R)), i, p, e.symm⟩
  · rintro ⟨N,hN,i,p,e⟩
    let cN := Support.cover R N.M
    letI : Module.Projective R N.M := hN
    obtain ⟨l,hl⟩ := Module.projective_lifting_property cN.π
      (LinearMap.id : N.M →ₗ[R] N.M) cN.onto
    apply (c.through a).mpr
    refine ⟨cN.n,l.comp i,p.comp cN.π,?_⟩
    calc
      _ = p.comp ((cN.π.comp l).comp i) := by simp only [LinearMap.comp_assoc]
      _ = p.comp i := by rw [hl, LinearMap.id_comp]
      _ = a := e.symm

#print axioms cover_freePart_iff_finite_projective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
