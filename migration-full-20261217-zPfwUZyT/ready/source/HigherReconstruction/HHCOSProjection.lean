import HigherReconstruction.HHCOSComposite
import HigherReconstruction.HHCOSFactors

/-!
# Compatibility of both adjoints with the coefficient projections

Compute on all homogeneous classes, so that the result can be specialized
to H⁰ without relying on definitional reduction of the degree shift.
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

variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}


variable (P : DGSide U Q) (s : Transition N U) (n : ∀ b, N.m [b] = 0)

def πAt (i : ℤ) : At.H P.weight P.dQ i →ₗ[k] S :=
  (At.boundaries P.weight P.dQ i).liftQ
    (P.π.toLinearMap.comp (At.cycles P.weight P.dQ i).subtype) (by
      intro x hx
      obtain ⟨y,_,e⟩ := hx
      change P.π x.val = 0
      exact (congrArg P.π e.symm).trans (P.π_dQ y))

theorem πAt_zero : πAt P 0 = project P := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (At.boundaries P.weight P.dQ 0).mkQ_surjective z
  exact (project_mk P x).symm

theorem πAt_class (q : ℤ) (x : Top k N.g q) :
    πAt P (q+1) (classes (taylor P s) n q x) = N.proj x.val := by
  change P.π (P.taylorQ s (letter x.val)) = N.proj x.val
  rw [taylor_letter]
  change P.π (P.unsuspend (unary s.f x.val)) = N.proj x.val
  rw [P.proj,transition_proj]

variable {φ} (t : Transition M U₁) (m : ∀ a, M.m [a] = 0)

include n in
theorem adjoint_compare (E : Envelope M m) (F : Iso φ M N)
    (f : StrictDG E.D.W E.D.d P₁.weight P₁.dQ)
    (g : StrictDG E.D.W E.D.d P₂.weight P₂.dQ)
    (ef : f.alg.toLinearMap.comp E.η = P₁.taylorQ t)
    (eg : g.alg.toLinearMap.comp E.η = composite P₂ s F)
    (i : ℤ) (z : At.H E.D.W E.D.d i) :
    πAt P₂ i (g.onH i z) = φ (πAt P₁ i (f.onH i z)) := by
  obtain ⟨q,rfl⟩ : ∃ q : ℤ, i = q+1 := ⟨i-1,by omega⟩
  obtain ⟨x,rfl⟩ := (E.quasi q).surjective z
  rw [adjoint_class E (taylor P₁ t) f ef,adjoint_class E (composite_taylor P₂ s F) g eg,
    composite_class P₂ s F m n,πAt_class,πAt_class]
  exact LinearMap.congr_fun F.projection x.val

end HigherReconstruction.HHPrimitive.COS
