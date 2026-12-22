import HigherReconstruction.D5GeoCompletedChartFamilies

/-! The same original pair and projector in the real disk module, and
then in the actual completion before cutting by t. These maps are the
existing familyRestriction, not newly chosen maps of a tensor model. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open GenericDoubleRoot Singular Weyl
open scoped TensorProduct
universe u
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

variable {K : Type u} [Field K] [CharZero K] [Algebra (Cartan K) (Base K)]
    (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c)
    {A V : Type u}
    [AddCommGroup A] [Module (Cartan K) A] [Module (Ambient K) A] [IsScalarTower (Cartan K) (Ambient K) A]
    [AddCommGroup V] [Module (Cartan K) V] [Module (Ambient K) V] [IsScalarTower (Cartan K) (Ambient K) V]
    (hA : OnFamily (K:=K) A) (hV : OnFamily (K:=K) V)
    (j : A →ₗ[Ambient K] V) (p : V →ₗ[Ambient K] A) (e₀ : Module.End (Ambient K) V)
local notation "B" => Cartan K
local notation "O" => Base K
local notation "D" => Surface c
local notation "R" => Local.BaseRing c
local notation "jD" => familyRestriction c mark hA hV j
local notation "pD" => familyRestriction c mark hV hA p
local notation "eD" => familyRestriction c mark hV hV e₀

theorem originalFamily_freeSplit_disk
    (split : p.comp j = LinearMap.id) (marked : j.comp p = e₀) :
    letI := diskModule c mark hA
    letI := diskModule c mark hV
    (pD).comp jD = LinearMap.id ∧ (jD).comp pD = eD := by
  letI := diskModule c mark hA
  letI := diskModule c mark hV
  constructor
  · apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a z =>
      change a ⊗ₜ[B] p (j z) = a ⊗ₜ[B] z
      rw [show p (j z) = z from LinearMap.congr_fun split z]
  · apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a z =>
      change a ⊗ₜ[B] j (p z) = a ⊗ₜ[B] e₀ z
      rw [show j (p z) = e₀ z from LinearMap.congr_fun marked z]

theorem originalFamily_freeSplit_complete
    (split : p.comp j = LinearMap.id) (marked : j.comp p = e₀) :
    letI := diskModule c mark hA
    letI := diskModule c mark hV
    ((pD).baseChange R).comp ((jD).baseChange R) = LinearMap.id ∧
      ((jD).baseChange R).comp ((pD).baseChange R) = (eD).baseChange R := by
  letI := diskModule c mark hA
  letI := diskModule c mark hV
  obtain ⟨hs, he⟩ := originalFamily_freeSplit_disk c mark hA hV j p e₀ split marked
  constructor
  · have h := congrArg (fun f : Module.End D (O ⊗[B] A) => f.baseChange R) hs
    simpa only [LinearMap.baseChange_comp, LinearMap.baseChange_id] using h
  · have h := congrArg (fun f : Module.End D (O ⊗[B] V) => f.baseChange R) he
    simpa only [LinearMap.baseChange_comp] using h

theorem originalFamily_freeInclusion_reads_twice (a : A) :
    letI := diskModule c mark hA
    letI := diskModule c mark hV
    jD ((1 : O) ⊗ₜ[B] a) = (1 : O) ⊗ₜ[B] j a ∧
      ((jD).baseChange R) ((1 : R) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] a)) =
        (1 : R) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] j a) := by
  letI := diskModule c mark hA
  letI := diskModule c mark hV
  refine ⟨rfl, ?_⟩
  simp only [LinearMap.baseChange_tmul,
    show jD ((1 : O) ⊗ₜ[B] a) = (1 : O) ⊗ₜ[B] j a from rfl]

#print axioms originalFamily_freeSplit_disk
#print axioms originalFamily_freeSplit_complete
#print axioms originalFamily_freeInclusion_reads_twice

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
