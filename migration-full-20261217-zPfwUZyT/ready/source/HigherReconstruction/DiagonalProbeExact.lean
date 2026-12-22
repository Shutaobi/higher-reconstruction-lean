import HigherReconstruction.DiagonalProbeCones

/-!
# Surjectivity and kernel of the cone projection

An arbitrary finite-free probe supplies a frame. Its basis is used
only to prove the statements; the map itself does not depend on it.
-/

namespace HigherReconstruction.DiagonalResidue
noncomputable section
open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal CompletedDiagonalOperators
open DiagonalWeights DiagonalCurved DiagonalPowerBoxes DiagonalTower
open DiagonalRect DiagonalExterior DiagonalPhi DiagonalEnd ExteriorFiniteBasis
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [CharZero k]
    {M : Type (max u v)} [AddCommGroup M] [Module (S k I) M]
    [Module (Coeff k I) M] [IsScalarTower (Coeff k I) (S k I) M]
    {F : MvPowerSeries I (Periodic k)} (h : Nonlinear F)
    (U : Object (Coeff k I) (S k I) M (period * put (difference F))) [DecidableEq I]

omit [IsScalarTower (Coeff k I) (S k I) M] in
theorem blocks_zero_iff (n : ℤ) (f : (hom U (diagonal F)).X n) :
    (toBlocks h U).app n f = 0 ↔
    ∀ i x, test (adapted F) i (f.val x) = 0 := by
  constructor
  · intro hz i x
    change Leg I ⊕ Leg I at i
    cases i with
    | inl j =>
      have he : first h U j n f = 0 := congrArg Prod.fst (congrFun hz j)
      exact congrArg (fun y : (rows h U (len I j)).X n => y.val x) he
    | inr j =>
      have he : second h U j n f = 0 := congrArg Prod.snd (congrFun hz j)
      exact congrArg (fun y : (rows h U (len I j)).X (n+1) => y.val x) he
  · intro ht
    funext j
    exact Prod.ext (Subtype.ext (LinearMap.ext (ht (Sum.inl j))))
      (Subtype.ext (LinearMap.ext (ht (Sum.inr j))))

variable (a : Frame U)
include a

theorem blocks_kernel (n : ℤ) (f : (hom U (diagonal F)).X n) :
    (toBlocks h U).app n f = 0 ↔ f ∈ idealPiece (hom U (diagonal F)) Finset.univ 0 n :=
  (blocks_zero_iff h U n f).trans (test_kernel a (adapted F) n f).symm

theorem blocks_surj (n : ℤ) : Function.Surjective ((toBlocks h U).app n) := by
  intro y
  let g : (adapted F).idx → M →ₗ[S k I] Bar k I :=
    Sum.elim (fun i => (y i).1.val) (fun i => (y i).2.val)
  have hg (i : (adapted F).idx) (j : a.idx) : g i (a.b j) ∈
      barPart k I (n+(adapted F).w i-a.w j) := by
    have hj : a.b j ∈ U.part (-a.w j) := by
      rw [a.grade]
      exact basis_mem _ _ _
    change Leg I ⊕ Leg I at i
    cases i with
    | inl i =>
      change g _ _ ∈ barPart k I (n+len I i-a.w j)
      rw [show n+len I i-a.w j= -a.w j+n+len I i by omega]
      exact (y i).1.property _ _ hj
    | inr i =>
      change g _ _ ∈ barPart k I (n+(len I i+1)-a.w j)
      rw [show n+(len I i+1)-a.w j= -a.w j+(n+1)+len I i by omega]
      exact (y i).2.property _ _ hj
  obtain ⟨f,hf⟩ := test_lift a (adapted F) n g hg
  refine ⟨f,?_⟩
  funext i
  exact Prod.ext (Subtype.ext (LinearMap.ext (hf (Sum.inl i))))
    (Subtype.ext (LinearMap.ext (hf (Sum.inr i))))

#print axioms blocks_kernel
#print axioms blocks_surj
end
end HigherReconstruction.DiagonalResidue
