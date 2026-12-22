import HigherReconstruction.PaperJoins.Sec051PeifferKernel
import HigherReconstruction.PaperJoins.Sec051PeifferColumnRow
import HigherReconstruction.PaperJoins.Sec051PeifferReinsert
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace HigherReconstruction.IdempotentWords.OriginalQuotientHomPC
open scoped TensorProduct
variable {k Λ : Type*} [Field k] [Ring Λ] [Algebra k Λ]
  (X : HigherReconstruction.IdempotentWords k Λ)
open HigherReconstruction.IdempotentWords.OriginalCoefficientPC

def surround (a b : Λ) : X.D →ₗ[k] X.D where
  toFun u := X.fragment.extension.act.L a (X.fragment.extension.act.R b u)
  map_add' u v :=
    (congrArg (X.fragment.extension.act.L a) ((X.fragment.extension.act.R b).map_add u v)).trans
      ((X.fragment.extension.act.L a).map_add _ _)
  map_smul' c u :=
    (congrArg (X.fragment.extension.act.L a) (X.fragment.extension.R_smul c b u)).trans
      (X.fragment.extension.L_smul c a _)

theorem surround_pure (a b : Λ) (x : X.L) (y : X.R) :
    surround X a b (X.π (x ⊗ₜ[k] y)) = X.π (X.shiftL a x ⊗ₜ[k] X.shiftR b y) := by
  change X.π (X.l a (X.r b (x ⊗ₜ[k] y))) = _
  rw [X.r_pure, X.l_pure]

theorem surround_kernel (u : LinearMap.ker X.bd) :
    surround X (1 - X.e) (1 - X.e) u.val = u.val := by
  have h := complement_fixes_original_kernel (X := X) u
  change X.fragment.extension.act.L (1 - X.e) (X.fragment.extension.act.R (1 - X.e) u.val) = u.val
  rw [h.2, h.1]

theorem eq_of_pure {N : Type*} [AddCommGroup N] [Module k N]
    (F G : X.D →ₗ[k] N) (f : X.L →ₗ[k] X.R →ₗ[k] N)
    (hF : ∀ x y, F (X.π (x ⊗ₜ[k] y)) = f x y)
    (hG : ∀ x y, G (X.π (x ⊗ₜ[k] y)) = f x y) : F = G := by
  have h (x : X.L) (a : X.C) (y : X.R) : f (X.LC x a) y = f x (X.CR a y) := by
    calc
      _ = F (X.π (X.LC x a ⊗ₜ[k] y)) := (hF _ _).symm
      _ = F (X.π (x ⊗ₜ[k] X.CR a y)) := congrArg F (X.balance x a y)
      _ = _ := hF _ _
  obtain ⟨g, _, unique⟩ := (X.balanced_tensor f).mpr h
  exact (unique F hF).trans (unique G hG).symm

end HigherReconstruction.IdempotentWords.OriginalQuotientHomPC

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalKernelEquivalencePC
open FiniteQuotient FiniteQuotient.Standard
open HigherReconstruction.IdempotentWords.OriginalQuotientHomPC
open HigherReconstruction.IdempotentWords.OriginalColumnRowPC (columnR rowR)
open OriginalColumnRowPC (originalColumnRow originalColumnRow_pure originalKernelRead tensorEvaluation)
open OriginalReinsertPC (cutCol cutRow reinsert reinsert_pure kernelReinsert)
open scoped TensorProduct
universe u
variable (k R M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

theorem read_reinsert (t : M ⊗[R] (M →ₗ[R] R)) :
    originalColumnRow k R M (reinsert k R M t) = t := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp only [map_zero]
  · intro v φ
    have hx : columnR R M (cutCol k R M v).val = v := one_smul R v
    have hy : rowR R M (cutRow k R M φ).val = φ := LinearMap.ext (fun _ => rfl)
    rw [reinsert_pure, originalColumnRow_pure, hx, hy]
  · intro a b ha hb
    simp only [map_add, ha, hb]

private theorem restore_col (x : (OriginalColumnRowPC.wordsPC k R M).L) :
    cutCol k R M (columnR R M x.val) = (OriginalColumnRowPC.wordsPC k R M).shiftL (1 - (OriginalColumnRowPC.wordsPC k R M).e) x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  have he : (OriginalColumnRowPC.wordsPC k R M).e z = z.1 • ((1, 0) : R × M) := by
    apply Prod.ext
    · exact (mul_one z.1).symm
    · exact (smul_zero z.1).symm
  have hx : x.val z = z.1 • x.val ((1, 0) : R × M) := by
    calc
      x.val z = x.val ((OriginalColumnRowPC.wordsPC k R M).e z) :=
        (congrArg (fun g : Module.End R (R × M) => g z) x.property).symm
      _ = x.val (z.1 • ((1, 0) : R × M)) := congrArg x.val he
      _ = _ := map_smul x.val _ _
  apply Prod.ext
  · change (0 : R) = (x.val z).1 - (x.val z).1
    exact (sub_self _).symm
  · change z.1 • (x.val ((1, 0) : R × M)).2 = (x.val z).2 - (0 : M)
    rw [sub_zero]
    exact (congrArg (fun p : R × M => p.2) hx).symm

private theorem restore_row (y : (OriginalColumnRowPC.wordsPC k R M).R) :
    cutRow k R M (rowR R M y.val) = (OriginalColumnRowPC.wordsPC k R M).shiftR (1 - (OriginalColumnRowPC.wordsPC k R M).e) y := by
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  have hf : (1 - (OriginalColumnRowPC.wordsPC k R M).e) z = ((0 : R), z.2) := by
    apply Prod.ext
    · exact sub_self z.1
    · exact sub_zero z.2
  change ((y.val ((0 : R), z.2)).1, (0 : M)) = y.val ((1 - (OriginalColumnRowPC.wordsPC k R M).e) z)
  rw [hf]
  exact congrArg (fun g : Module.End R (R × M) => g ((0 : R), z.2)) y.property

private def reinsertLinear : M ⊗[R] (M →ₗ[R] R) →ₗ[k] (OriginalColumnRowPC.wordsPC k R M).D where
  toFun := reinsert k R M
  map_add' := (reinsert k R M).map_add
  map_smul' c t := by
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp only [smul_zero, map_zero]
    · intro v φ
      calc
        reinsert k R M (c • (v ⊗ₜ[R] φ)) = reinsert k R M ((c • v) ⊗ₜ[R] φ) :=
          congrArg (reinsert k R M) (TensorProduct.smul_tmul' c v φ)
        _ = (OriginalColumnRowPC.wordsPC k R M).π (cutCol k R M (c • v) ⊗ₜ[k] cutRow k R M φ) := reinsert_pure k R M _ _
        _ = (OriginalColumnRowPC.wordsPC k R M).π ((c • cutCol k R M v) ⊗ₜ[k] cutRow k R M φ) := by rw [map_smul]
        _ = (OriginalColumnRowPC.wordsPC k R M).π (c • (cutCol k R M v ⊗ₜ[k] cutRow k R M φ)) :=
          congrArg (OriginalColumnRowPC.wordsPC k R M).π (TensorProduct.smul_tmul' c (cutCol k R M v) (cutRow k R M φ)).symm
        _ = c • (OriginalColumnRowPC.wordsPC k R M).π (cutCol k R M v ⊗ₜ[k] cutRow k R M φ) := map_smul (OriginalColumnRowPC.wordsPC k R M).π _ _
        _ = c • reinsert k R M (v ⊗ₜ[R] φ) :=
          congrArg (c • ·) (reinsert_pure k R M v φ).symm
    · intro t t' h h'
      simp only [smul_add, map_add, h, h']

theorem reinsert_read (z : (OriginalColumnRowPC.wordsPC k R M).D) :
    reinsert k R M (originalColumnRow k R M z) =
      surround (OriginalColumnRowPC.wordsPC k R M) (1 - (OriginalColumnRowPC.wordsPC k R M).e) (1 - (OriginalColumnRowPC.wordsPC k R M).e) z := by
  let p := 1 - (OriginalColumnRowPC.wordsPC k R M).e
  let F := (reinsertLinear k R M).comp (originalColumnRow k R M)
  let G := surround (OriginalColumnRowPC.wordsPC k R M) p p
  let fc := ((columnR R M).restrictScalars k).domRestrict (OriginalColumnRowPC.wordsPC k R M).L
  let fr := ((rowR R M).restrictScalars k).domRestrict (OriginalColumnRowPC.wordsPC k R M).R
  let f := (OriginalReinsertPC.single k R M).compl₁₂ fc fr
  have hF (x : (OriginalColumnRowPC.wordsPC k R M).L) (y : (OriginalColumnRowPC.wordsPC k R M).R) : F ((OriginalColumnRowPC.wordsPC k R M).π (x ⊗ₜ[k] y)) = f x y := by
    change reinsert k R M (originalColumnRow k R M ((OriginalColumnRowPC.wordsPC k R M).π (x ⊗ₜ[k] y))) =
      (OriginalColumnRowPC.wordsPC k R M).π (cutCol k R M (columnR R M x.val) ⊗ₜ[k] cutRow k R M (rowR R M y.val))
    rw [originalColumnRow_pure, reinsert_pure]
  have hG (x : (OriginalColumnRowPC.wordsPC k R M).L) (y : (OriginalColumnRowPC.wordsPC k R M).R) : G ((OriginalColumnRowPC.wordsPC k R M).π (x ⊗ₜ[k] y)) = f x y := by
    change surround (OriginalColumnRowPC.wordsPC k R M) p p ((OriginalColumnRowPC.wordsPC k R M).π (x ⊗ₜ[k] y)) =
      (OriginalColumnRowPC.wordsPC k R M).π (cutCol k R M (columnR R M x.val) ⊗ₜ[k] cutRow k R M (rowR R M y.val))
    rw [surround_pure, restore_col, restore_row]
  exact LinearMap.congr_fun (eq_of_pure (OriginalColumnRowPC.wordsPC k R M) F G f hF hG) z

theorem reinsert_read_kernel (u : LinearMap.ker (OriginalColumnRowPC.wordsPC k R M).bd) :
    reinsert k R M (originalColumnRow k R M u.val) = u.val :=
  (reinsert_read k R M u.val).trans (surround_kernel (OriginalColumnRowPC.wordsPC k R M) u)

theorem kernelRead_bijective : Function.Bijective (originalKernelRead k R M) := by
  constructor
  · intro u v h
    apply Subtype.ext
    have hc : originalColumnRow k R M u.val = originalColumnRow k R M v.val :=
      congrArg Subtype.val h
    calc
      u.val = reinsert k R M (originalColumnRow k R M u.val) := (reinsert_read_kernel k R M u).symm
      _ = reinsert k R M (originalColumnRow k R M v.val) := congrArg (reinsert k R M) hc
      _ = v.val := reinsert_read_kernel k R M v
  · intro t
    let z := kernelReinsert k R M ⟨t.val, t.property⟩
    exact ⟨z, Subtype.ext (read_reinsert k R M t.val)⟩

def kernelEquiv : LinearMap.ker (OriginalColumnRowPC.wordsPC k R M).bd ≃ₗ[k]
    LinearMap.ker ((tensorEvaluation R M).restrictScalars k) :=
  LinearEquiv.ofBijective (originalKernelRead k R M) (kernelRead_bijective k R M)

#print axioms reinsert_read
#print axioms kernelEquiv
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalKernelEquivalencePC
