import Mathlib.LinearAlgebra.Dual.Defs

/-! A perfect pairing restricts to a perfectly paired projective
summand when the projection is self-adjoint. No freeness or
symmetry of the whole bilinear form is required. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v w
variable {R : Type u} {L : Type v} {M : Type w} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M]

def actualSelfAdjointRetract_pairing
    (B : L ≃ₗ[R] Module.Dual R L) (i : M →ₗ[R] L) (p : L →ₗ[R] M)
    (split : p.comp i = LinearMap.id)
    (self : ∀ x y : L, B (i (p x)) y = B x (i (p y))) :
    M ≃ₗ[R] Module.Dual R M := by
  let f := i.dualMap.comp (B.toLinearMap.comp i)
  let g := p.comp (B.symm.toLinearMap.comp p.dualMap)
  have hp (x : M) : p (i x) = x := LinearMap.congr_fun split x
  have fg : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro y
    let w := B.symm (p.dualMap z)
    change B (i (p w)) (i y) = z y
    calc
      _ = B w (i (p (i y))) := self w (i y)
      _ = B w (i y) := congrArg (fun x : M => B w (i x)) (hp y)
      _ = (p.dualMap z) (i y) :=
        LinearMap.congr_fun (B.apply_symm_apply (p.dualMap z)) (i y)
      _ = _ := congrArg z (hp y)
  have gf : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have h : p.dualMap (i.dualMap (B (i x))) = B (i x) := by
      apply LinearMap.ext
      intro y
      change B (i x) (i (p y)) = B (i x) y
      exact (self (i x) y).symm.trans (congrArg (fun z : M => B (i z) y) (hp x))
    change p (B.symm (p.dualMap (i.dualMap (B (i x))))) = x
    rw [h, B.symm_apply_apply]
    exact hp x
  exact { f with
    invFun := g
    left_inv := fun x => LinearMap.congr_fun gf x
    right_inv := fun z => LinearMap.congr_fun fg z }

theorem actualSelfAdjointRetract_pairing_reads
    (B : L ≃ₗ[R] Module.Dual R L) (i : M →ₗ[R] L) (p : L →ₗ[R] M)
    (split : p.comp i = LinearMap.id)
    (self : ∀ x y : L, B (i (p x)) y = B x (i (p y))) (x y : M) :
    actualSelfAdjointRetract_pairing B i p split self x y = B (i x) (i y) :=
  rfl

#print axioms actualSelfAdjointRetract_pairing
#print axioms actualSelfAdjointRetract_pairing_reads
end HigherReconstruction.D5ActualAffine
end
