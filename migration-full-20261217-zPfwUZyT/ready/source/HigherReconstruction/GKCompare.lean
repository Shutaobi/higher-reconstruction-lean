import HigherReconstruction.GKArrow
import HigherReconstruction.GKModel

/-!
# From H⁰ identifications to a zigzag of ordinary dg algebra quasi-isomorphisms
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Extension
open Chain Weights Ordinary
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]
  {W : Series k J} {V : Series k K}

variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

variable [CharZero k]

theorem compare (law : KellerYang k)
    (q : MinPres k L A) {w : L → ℕ} (hw : ∀ a, 0 < w a)
    (h : Homogeneous w (kernel q)) (criterion : JetCriterion k L)
    {S T : DG k} (p : Model S) (r : Model T)
    (φ : (Coh.algebra S).carrier.T ≃ₐ[k] A)
    (ψ : (Coh.algebra T).carrier.T ≃ₐ[k] A) :
    Nonempty (DG.Zigzag S T) := by
  obtain ⟨J,finJ,W,G,⟨u⟩⟩ := p
  obtain ⟨K,finK,V,H,⟨v⟩⟩ := r
  letI := finJ
  letI := finK
  have hg := recognize G H ((Coh.along u).symm.trans φ) ((Coh.along v).symm.trans ψ)
    q hw h criterion
  obtain ⟨e⟩ := law G H hg
  exact ⟨(DG.Zigzag.fwd u e.arrow).concat v.symm⟩

theorem compare_graded (law : KellerYang k)
    (q : MinPres k L A) {w : L → ℕ} (hw : ∀ a, 0 < w a)
    (h : DegreeCompatible w q) (criterion : JetCriterion k L)
    {S T : DG k} (p : Model S) (r : Model T)
    (φ : (Coh.algebra S).carrier.T ≃ₐ[k] A)
    (ψ : (Coh.algebra T).carrier.T ≃ₐ[k] A) :
    Nonempty (DG.Zigzag S T) :=
  compare law q hw (kernel_homogeneous q h) criterion p r φ ψ

theorem identifies (law : KellerYang k)
    (q : MinPres k L A) {w : L → ℕ} (hw : ∀ a, 0 < w a)
    (h : Homogeneous w (kernel q)) (criterion : JetCriterion k L)
    {S T : DG k} (p : Model S) (r : Model T)
    (φ : (Coh.algebra S).carrier.T ≃ₐ[k] A)
    (ψ : (Coh.algebra T).carrier.T ≃ₐ[k] A) :
    ∃ (z : DG.Zigzag S T) (g : A ≃ₐ[k] A),
       ∀ x, g (φ x) = ψ (Coh.along z x) := by
  obtain ⟨z⟩ := compare law q hw h criterion p r φ ψ
  refine ⟨z,(φ.symm.trans (Coh.along z)).trans ψ,?_⟩
  intro x
  change ψ (Coh.along z (φ.symm (φ x))) = _
  rw [AlgEquiv.symm_apply_apply]

#print axioms compare
#print axioms compare_graded
#print axioms identifies
end Extension
end HigherReconstruction.PCDual.GZ.Jacobi
