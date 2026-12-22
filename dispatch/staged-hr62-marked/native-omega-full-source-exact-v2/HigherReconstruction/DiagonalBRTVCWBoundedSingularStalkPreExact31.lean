import HigherReconstruction.DiagonalBRTVCWSourceKernelRowExact31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularPreLocal31

/-! The pre-Θ sequence on the full literal Ω-stage Hom complexes is
degreewise short exact for a surjective stalk map. This uses the full
carrier and the actual preChain, not a truncated replacement. Vanishing
of the kernel term's H⁻¹ and H⁰ is a separate large-stage question. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
open scoped TensorProduct
open StalkBounded (object ordinaryKernelCoh31)
open BoundedSingularStage (Carrier idx)
open BoundedSingularPreStage (preLinear)
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N T : Coh R}

private theorem tensor_zero {U : Coh R} (hz : ∀ x : U.M, x = 0) :
    ∀ (p : ℕ) (x : stage k U p), x = 0
  | 0, x => hz x
  | p+1, x => by
    refine TensorProduct.induction_on x rfl ?_ ?_
    · intro a b
      rw [tensor_zero hz p b, TensorProduct.tmul_zero]
    · intro a b ha hb
      rw [ha, hb, zero_add]

private theorem offSourceDegree {M T : Coh R} {t : ℕ} {q : ℤ}
    (a : Carrier k (object M) (object T) t q) (p : ℕ) (i : ℤ) (hi : i ≠ 0) :
    a p i = 0 := by
  letI : Subsingleton ((object M).term i).M := StalkComplex.nonzero_degree_trivial M i hi
  apply LinearMap.ext
  intro x
  change a p i x = 0
  rw [tensor_zero k (fun z : ((object M).term i).M => Subsingleton.elim z 0) p x, map_zero]

def stalkPre31 (f : M.M →ₗ[R] N.M) (q : ℤ) (t : ℕ) :
    Carrier k (object N) (object T) t q →ₗ[k] Carrier k (object M) (object T) t q :=
  preLinear k (A:=object M) (B:=object N) (C:=object T) (StalkComplex.morphism f) q t

theorem stalkPre_component_zero31 (f : M.M →ₗ[R] N.M) (q : ℤ) (p t : ℕ)
    (a : Carrier k (object N) (object T) t q) :
    stalkPre31 k (T:=T) f q t a p 0 =
      rowPre31 k (T:=(object T).term (idx q p t 0)) f p t (a p 0) := rfl

variable (f : M.M →ₗ[R] N.M) (hFin : Module.Finite R (LinearMap.ker f))
local notation "K₀" => ordinaryKernelCoh31 f hFin

theorem stalkPre_injective31 (hf : Function.Surjective f) (q : ℤ) (t : ℕ) :
    Function.Injective (stalkPre31 k (T:=T) f q t) := by
  intro a b h
  funext p i
  by_cases hi : i = 0
  · subst i
    apply rowPre_injective31 k (T:=(object T).term (idx q p t 0)) f hFin hf p t
    exact congrFun (congrFun h p) 0
  · rw [offSourceDegree k a p i hi, offSourceDegree k b p i hi]

theorem stalkPre_kernel_surjective31 (hf : Function.Surjective f) (q : ℤ) (t : ℕ) :
    Function.Surjective (stalkPre31 k (M:=K₀) (T:=T) (kernelIncl31 f hFin) q t) := by
  classical
  intro a
  have h (p : ℕ) : ∃ g : RowAt k M ((object T).term (idx q p t 0)) p t,
      rowPre31 k (M:=K₀) (T:=(object T).term (idx q p t 0)) (kernelIncl31 f hFin) p t g = a p 0 :=
    rowPre_kernel_surjective31 k f hFin hf p t (a p 0)
  choose g hg using h
  let b : Carrier k (object M) (object T) t q := fun p i =>
    if e : i = 0 then (by subst i; exact g p) else 0
  refine ⟨b, ?_⟩
  funext p i
  by_cases hi : i = 0
  · subst i
    rw [stalkPre_component_zero31]
    simpa only [b, dif_pos rfl] using hg p
  · rw [offSourceDegree k _ p i hi, offSourceDegree k a p i hi]

theorem stalkPre_kernel_exact31 (hf : Function.Surjective f) (q : ℤ) (t : ℕ)
    (a : Carrier k (object M) (object T) t q) :
    stalkPre31 k (M:=K₀) (T:=T) (kernelIncl31 f hFin) q t a = 0 ↔
      ∃ b : Carrier k (object N) (object T) t q, stalkPre31 k (T:=T) f q t b = a := by
  classical
  constructor
  · intro ha
    have h (p : ℕ) : ∃ g : RowAt k N ((object T).term (idx q p t 0)) p t,
        rowPre31 k (T:=(object T).term (idx q p t 0)) f p t g = a p 0 :=
      (rowPre_kernel_exact31 k f hFin hf p t (a p 0)).1 (congrFun (congrFun ha p) 0)
    choose g hg using h
    let b : Carrier k (object N) (object T) t q := fun p i =>
      if e : i = 0 then (by subst i; exact g p) else 0
    refine ⟨b, ?_⟩
    funext p i
    by_cases hi : i = 0
    · subst i
      rw [stalkPre_component_zero31]
      simpa only [b, dif_pos rfl] using hg p
    · rw [offSourceDegree k _ p i hi, offSourceDegree k a p i hi]
  · rintro ⟨b,rfl⟩
    funext p i
    by_cases hi : i = 0
    · subst i
      change ((b p 0).comp (stageF31 k f p)).comp (stageJ31 k f hFin p) = 0
      rw [LinearMap.comp_assoc, stage_kernel_composite_zero31, LinearMap.comp_zero]
    · exact offSourceDegree k _ p i hi

#print axioms stalkPre_component_zero31
#print axioms stalkPre_injective31
#print axioms stalkPre_kernel_surjective31
#print axioms stalkPre_kernel_exact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.SourceKernelStage31
end
