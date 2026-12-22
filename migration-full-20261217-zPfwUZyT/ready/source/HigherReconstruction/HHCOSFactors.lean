import HigherReconstruction.HHCOSInput

/-!
# Two-out-of-three in every cohomological degree

The external adjunction only factors the Taylor map. The argument
below identifies that factorization on cycle representatives and proves
that a quasi-isomorphism has a quasi-isomorphic strict adjoint.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


variable {m : ∀ a, M.m [a] = 0} (E : Envelope M m)
  {W : ℤ → Submodule k Q} {d : Q →ₗ[k] Q} {p : Words k A →ₗ[k] Q}
  (h : Taylor M W d p) (f : StrictDG E.D.W E.D.d W d)
  (eq : f.alg.toLinearMap.comp E.η = p)

include eq in
theorem adjoint_class (q : ℤ) (x : Top k M.g q) :
    f.onH (q+1) (classes E.morphism m q x) = classes h m q x := by
  rw [classes,LinearMap.comp_apply,StrictDG.onH_mk,classes,LinearMap.comp_apply]
  apply congrArg (At.boundaries W d (q+1)).mkQ
  apply Subtype.ext
  exact LinearMap.congr_fun eq (letter x.val)

include eq in
theorem adjoint_quasi (hp : ∀ q, Function.Bijective (classes h m q)) : f.QuasiIso := by
  intro i
  obtain ⟨q,rfl⟩ : ∃ q : ℤ, i = q+1 := ⟨i-1,by omega⟩
  apply (Function.Bijective.of_comp_iff _ (E.quasi q)).mp
  rw [show ⇑(f.onH (q+1)) ∘ ⇑(classes E.morphism m q) = ⇑(classes h m q)
    from funext (adjoint_class E h f eq q)]
  exact hp q

theorem adjoint (valid : Laws W d) (hp : ∀ q, Function.Bijective (classes h m q)) :
    ∃ q : StrictDG E.D.W E.D.d W d, q.alg.toLinearMap.comp E.η = p ∧ q.QuasiIso := by
  obtain ⟨q,e,_⟩ := E.adjunction valid p h
  exact ⟨q,e,adjoint_quasi E h q e hp⟩

end HigherReconstruction.HHPrimitive.COS
