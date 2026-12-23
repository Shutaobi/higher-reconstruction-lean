import HigherReconstruction.D5GeoCompletedChartExtracted
import HigherReconstruction.D5GeoCompletedChartFullRead

/-! Native first two terms, for the very i and d₀ supplied to coherent_of_acyclic.
No comparison to an unspecified global endomorphism ring is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl Cech
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 8000
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {Γ E : Type u} [Ring Γ] [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ]
    [IsScalarTower (Cartan K) (Ambient K) Γ]
    [Ring E] [Algebra (Cartan K) E] [Algebra (Ambient K) E]
    [IsScalarTower (Cartan K) (Ambient K) E]
    [Algebra (Surface c) (Base K ⊗[Cartan K] Γ)]
    [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] Γ)]
    [Algebra (Surface c) (Base K ⊗[Cartan K] E)]
    [IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] E)]
    {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module (Cartan K) (M n)]
    [∀ n, Module (Ambient K) (M n)] [∀ n, IsScalarTower (Cartan K) (Ambient K) (M n)]
    [∀ n, Module (Surface c) (Base K ⊗[Cartan K] M n)]
    [∀ n, IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] M n)]
    (hΓ : OnCoordinates c Γ) (hE : OnCoordinates c E) (hM : ∀ n, OnCoordinates c (M n))
    (i : Γ →ₐ[Ambient K] E) (d₀ : E →ₗ[Ambient K] M 0)
    (d : ∀ n, M n →ₗ[Ambient K] M (n+1))
local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c

/-- The double-base-change image is canonically the single-base-change ORIGINAL
algebra; its native singleton read is exactly (base R i). The single kernel
is proved exact via the degree-one comparison, not presumed. For the last
formula take a=T.E none, r=1, or a=1 and arbitrary r. -/
theorem originalCompletedFirstKernelAndLabel22
    (he : Augmented (i.restrictScalars B).toLinearMap (d₀.restrictScalars B)
      (fun n => (d n).restrictScalars B))
    (bound : Bounded M) (flat : ∀ n, Module.Flat B (M n)) :
    let L := centralSquare c mark
    let bΓ := on_original c mark hΓ
    let bE := on_original c mark hE
    let j := diskAugment L bΓ bE i
    let g₀ := diskRestriction L bE (on_original c mark (hM 0)) d₀
    let η₀ := markedTerm (completedSquare c mark) bE
    let η₁ := compareComplete c mark (hM 0)
    (∀ x, η₁ (g₀.baseChange R x) = d₀.baseChange R (η₀ x)) ∧
    ∃ ψ : (base R j).range ≃ₐ[R] (R ⊗[Ambient K] Γ),
      (∀ z, η₀ z.val = base R i (ψ z)) ∧
      (∀ y, y ∈ (base R i).range ↔ d₀.baseChange R y = 0) ∧
      ∀ (r : R) (a : Γ),
        ψ ((base R j).rangeRestrict (r ⊗ₜ[D] ((1 : O) ⊗ₜ[B] a))) = r ⊗ₜ[Ambient K] a := by
  letI := Affine.flat c
  let L := centralSquare c mark
  let bΓ := on_original c mark hΓ
  let bE := on_original c mark hE
  let bM := fun n => on_original c mark (hM n)
  let j := diskAugment L bΓ bE i
  let g₀ := diskRestriction L bE (bM 0) d₀
  let ηΓ := markedTerm (completedSquare c mark) bΓ
  let η₀ := markedTerm (completedSquare c mark) bE
  let η₁ := compareComplete c mark (hM 0)
  have ac := completed_same_complex (M:=M) L bΓ bE i bM d₀ d R he bound flat
  obtain ⟨q,hq⟩ := ac.2.2
  have sq (x : R ⊗[D] (O ⊗[B] E)) :
      η₁ (g₀.baseChange R x) = d₀.baseChange R (η₀ x) :=
    term_natural (completedSquare c mark) bE (bM 0) d₀ g₀ (fun _ => rfl) x
  have aug (x : R ⊗[D] (O ⊗[B] Γ)) :
      η₀ (base R j x) = base R i (ηΓ x) :=
    markedTerm_natural (completedSquare c mark) bΓ bE i.toLinearMap j.toLinearMap
      (fun _ => rfl) x
  have back (y : (base R j).range) : base R j (q.symm y) = y.val :=
    (hq _).symm.trans (congrArg Subtype.val (q.apply_symm_apply y))
  refine ⟨sq, q.symm.trans ηΓ, ?_, ?_, ?_⟩
  · intro y
    exact (congrArg η₀ (back y)).symm.trans (aug _)
  · intro y
    constructor
    · rintro ⟨a, rfl⟩
      let z := base R j (ηΓ.symm a)
      have hz : g₀.baseChange R z = 0 := (ac.2.1 z).1 ⟨_,rfl⟩
      have hy : η₀ z = base R i a :=
        (aug _).trans (congrArg (base R i) (ηΓ.apply_symm_apply a))
      exact (congrArg (d₀.baseChange R) hy).symm.trans <|
        (sq z).symm.trans ((congrArg η₁ hz).trans (map_zero η₁))
    · intro hy
      have hz : g₀.baseChange R (η₀.symm y) = 0 := by
        apply η₁.injective
        exact (sq _).trans ((congrArg (d₀.baseChange R) (η₀.apply_symm_apply y)).trans
          (hy.trans (map_zero η₁).symm))
      obtain ⟨v,hv⟩ := (ac.2.1 (η₀.symm y)).2 hz
      exact ⟨ηΓ v, (aug v).symm.trans ((congrArg η₀ hv).trans (η₀.apply_symm_apply y))⟩
  · intro r a
    let v := r ⊗ₜ[D] ((1 : O) ⊗ₜ[B] a)
    have hv : q v = (base R j).rangeRestrict v := Subtype.ext (hq v)
    change ηΓ (q.symm ((base R j).rangeRestrict v)) = _
    rw [← hv, q.symm_apply_apply]
    exact markedTerm_scalar (completedSquare c mark) bΓ r a

#print axioms originalCompletedFirstKernelAndLabel22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
