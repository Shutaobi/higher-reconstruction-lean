import HigherReconstruction.PeifferIdempotent
import HigherReconstruction.PeifferStableMap
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.BilinearMap

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.IdempotentWords.OriginalColumnRowPC
open scoped TensorProduct

section Bare
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

def columnR : (Module.End R (R × M)) →ₗ[R] M where
  toFun x := (x ((1 : R), (0 : M))).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowR : (Module.End R (R × M)) →ₗ[R] (M →ₗ[R] R) where
  toFun y := (LinearMap.fst R R M).comp (y.comp (LinearMap.inr R R M))
  map_add' _ _ := LinearMap.ext (fun _ => rfl)
  map_smul' _ _ := LinearMap.ext (fun _ => rfl)

private theorem scale_first (s : R) : ((s, 0) : R × M) = s • ((1, 0) : R × M) := by
  apply Prod.ext
  · change s = s * 1
    exact (mul_one s).symm
  · change (0 : M) = s • (0 : M)
    exact (smul_zero s).symm

private theorem through_first (e a : Module.End R (R × M))
    (hep : ∀ z : R × M, e z = (z.1, 0)) (ha : a * e = a) (z : R × M) :
    a z = z.1 • a ((1 : R), (0 : M)) := by
  have H : a (e z) = a z := congrArg (fun g : Module.End R (R × M) => g z) ha
  calc
    a z = a (e z) := H.symm
    _ = a (z.1 • ((1, 0) : R × M)) :=
      congrArg a ((hep z).trans (scale_first R M z.1))
    _ = _ := map_smul a _ _

private theorem into_first (e a : Module.End R (R × M))
    (hep : ∀ z : R × M, e z = (z.1, 0)) (ha : e * a = a) (z : R × M) :
    a z = ((a z).1, 0) := by
  have H : e (a z) = a z := congrArg (fun g : Module.End R (R × M) => g z) ha
  exact H.symm.trans (hep _)

theorem actual_middle_balance (e l a y : Module.End R (R × M))
    (hep : ∀ z : R × M, e z = (z.1, 0)) (hae : a * e = a) (hea : e * a = a) :
    columnR R M (l * a) ⊗ₜ[R] rowR R M y =
      columnR R M l ⊗ₜ[R] rowR R M (a * y) := by
  let s : R := (a ((1 : R), (0 : M))).1
  have ca : a ((1 : R), (0 : M)) = ((s, 0) : R × M) :=
    into_first R M e a hep hea _
  have hc : columnR R M (l * a) = s • columnR R M l := by
    exact congrArg (fun p : R × M => p.2)
      ((congrArg l (ca.trans (scale_first R M s))).trans
        (map_smul l s ((1, 0) : R × M)))
  have hr : rowR R M (a * y) = s • rowR R M y := by
    apply LinearMap.ext
    intro m
    have h := congrArg (fun p : R × M => p.1)
      (through_first R M e a hep hae (y ((0 : R), m)))
    change (a (y ((0 : R), m))).1 = (y ((0 : R), m)).1 * s at h
    change (a (y ((0 : R), m))).1 = s * (y ((0 : R), m)).1
    exact h.trans (mul_comm _ _)
  rw [hc, hr]
  exact TensorProduct.smul_tmul (R := R) s _ _
end Bare

section Words
variable {k R M : Type*} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
variable (X : HigherReconstruction.IdempotentWords k (Module.End R (R × M)))

private def wordForm : X.L →ₗ[k] X.R →ₗ[k] M ⊗[R] (M →ₗ[R] R) :=
  (LinearMap.restrictScalars₁₂ k k
    ((TensorProduct.mk R M (M →ₗ[R] R)).compl₁₂ (columnR R M) (rowR R M))).domRestrict₁₂ X.L X.R

variable (hep : ∀ z : R × M, X.e z = (z.1, 0))

include hep in
private theorem exists_read :
    ∃! g : X.D →ₗ[k] M ⊗[R] (M →ₗ[R] R),
      ∀ (x : X.L) (y : X.R), g (X.π (x ⊗ₜ[k] y)) = wordForm X x y := by
  apply (X.balanced_tensor (wordForm X)).mpr
  intro l a y
  change columnR R M (l.val * a.val) ⊗ₜ[R] rowR R M y.val =
    columnR R M l.val ⊗ₜ[R] rowR R M (a.val * y.val)
  exact actual_middle_balance R M X.e l.val a.val y.val hep a.property.1 a.property.2

include hep in
def read : X.D →ₗ[k] M ⊗[R] (M →ₗ[R] R) := Classical.choose (exists_read X hep)

theorem read_pure (x : X.L) (y : X.R) :
    read X hep (X.π (x ⊗ₜ[k] y)) = columnR R M x.val ⊗ₜ[R] rowR R M y.val :=
  (Classical.choose_spec (exists_read X hep)).1 x y

theorem read_complement_word (x : X.L) (y : X.R) :
    read X hep (X.π (X.word ((1 - X.e) * x.val) (y.val * (1 - X.e)))) =
      columnR R M x.val ⊗ₜ[R] rowR R M y.val := by
  let x' : X.L := ⟨(1 - X.e) * x.val, by
    change ((1 - X.e) * x.val) * X.e = (1 - X.e) * x.val
    rw [mul_assoc, x.property]⟩
  let y' : X.R := ⟨y.val * (1 - X.e), by
    change X.e * (y.val * (1 - X.e)) = y.val * (1 - X.e)
    rw [← mul_assoc, y.property]⟩
  have hc : columnR R M x'.val = columnR R M x.val := by
    change (x.val ((1 : R), (0 : M))).2 - (X.e (x.val ((1 : R), (0 : M)))).2 = _
    rw [hep]
    exact sub_zero _
  have hr : rowR R M y'.val = rowR R M y.val := by
    apply LinearMap.ext
    intro m
    change (y.val (((0 : R), m) - X.e ((0 : R), m))).1 = _
    have h : X.e ((0 : R), m) = (0 : R × M) := hep _
    rw [h, sub_zero]
    rfl
  change read X hep (X.π (X.word x'.val y'.val)) = _
  rw [X.word_pure x' y', read_pure, hc, hr]
include hep in
theorem bd_pure_second (x : X.L) (y : X.R) (m : M) :
    ((X.bd (X.π (x ⊗ₜ[k] y))) ((0 : R), m)).2 =
      (rowR R M y.val m) • columnR R M x.val := by
  rw [X.bd_pure]
  exact congrArg (fun p : R × M => p.2)
    (through_first R M X.e x.val hep x.property (y.val ((0 : R), m)))

end Words

#print axioms actual_middle_balance
#print axioms read_complement_word
end HigherReconstruction.IdempotentWords.OriginalColumnRowPC

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalColumnRowPC
open FiniteQuotient FiniteQuotient.Standard
open HigherReconstruction.IdempotentWords.OriginalColumnRowPC
open scoped TensorProduct
universe u
section Eval
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

private def rankOne (v : M) (φ : M →ₗ[R] R) : Module.End R M where
  toFun m := (φ m) • v
  map_add' m n := by rw [map_add, add_smul]
  map_smul' c m := by
    rw [map_smul]
    exact mul_smul c (φ m) v

private def rankOneForm : M →ₗ[R] (M →ₗ[R] R) →ₗ[R] Module.End R M :=
  LinearMap.mk₂ R (rankOne R M)
    (fun u v φ => LinearMap.ext (fun m => smul_add (φ m) u v))
    (fun c v φ => LinearMap.ext (fun m => smul_comm (φ m) c v))
    (fun v φ ψ => LinearMap.ext (fun m => add_smul (φ m) (ψ m) v))
    (fun c v φ => LinearMap.ext (fun m => mul_smul c (φ m) v))

def tensorEvaluation : M ⊗[R] (M →ₗ[R] R) →ₗ[R] Module.End R M :=
  TensorProduct.lift (rankOneForm R M)

theorem tensorEvaluation_pure (v : M) (φ : M →ₗ[R] R) (m : M) :
    tensorEvaluation R M (v ⊗ₜ[R] φ) m = φ m • v := by
  rw [tensorEvaluation, TensorProduct.lift.tmul]
  rfl

private def clipLinearR : Module.End R (R × M) →ₗ[R] Module.End R M where
  toFun := Standard.clip
  map_add' f g := by
    apply LinearMap.ext
    intro m
    change (f ((0 : R), m) + g ((0 : R), m)).2 =
      (f ((0 : R), m)).2 + (g ((0 : R), m)).2
    rfl
  map_smul' c f := by
    apply LinearMap.ext
    intro m
    change (c • f ((0 : R), m)).2 = c • (f ((0 : R), m)).2
    rfl
end Eval

variable (k R M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

abbrev wordsPC : HigherReconstruction.IdempotentWords k (Module.End R (R × M)) :=
  ((Standard.C R M).data k).words

def originalColumnRow : (wordsPC k R M).D →ₗ[k] M ⊗[R] (M →ₗ[R] R) :=
  read (wordsPC k R M) (fun _ => rfl)

theorem originalColumnRow_pure (x : (wordsPC k R M).L) (y : (wordsPC k R M).R) :
    originalColumnRow k R M ((wordsPC k R M).π (x ⊗ₜ[k] y)) =
      columnR R M x.val ⊗ₜ[R] rowR R M y.val :=
  read_pure (wordsPC k R M) (fun _ => rfl) x y

theorem originalColumnRow_sandwich (x : (wordsPC k R M).L) (y : (wordsPC k R M).R) :
    originalColumnRow k R M
      ((wordsPC k R M).π ((wordsPC k R M).word ((1 - (wordsPC k R M).e) * x.val) (y.val * (1 - (wordsPC k R M).e)))) =
        columnR R M x.val ⊗ₜ[R] rowR R M y.val :=
  read_complement_word (wordsPC k R M) (fun _ => rfl) x y

theorem originalBoundary_rankOne (x : (wordsPC k R M).L) (y : (wordsPC k R M).R) (m : M) :
    Standard.clip ((wordsPC k R M).bd ((wordsPC k R M).π (x ⊗ₜ[k] y))) m =
      (rowR R M y.val m) • columnR R M x.val :=
  bd_pure_second (wordsPC k R M) (fun _ => rfl) x y m

theorem originalBoundary_all (z : (wordsPC k R M).D) :
    tensorEvaluation R M (originalColumnRow k R M z) = Standard.clip ((wordsPC k R M).bd z) := by
  let F : (wordsPC k R M).D →ₗ[k] Module.End R M :=
    ((tensorEvaluation R M).restrictScalars k).comp (originalColumnRow k R M)
  let G : (wordsPC k R M).D →ₗ[k] Module.End R M := ((clipLinearR R M).restrictScalars k).comp (wordsPC k R M).bd
  change F z = G z
  let f : (wordsPC k R M).L →ₗ[k] (wordsPC k R M).R →ₗ[k] Module.End R M :=
    ((LinearMap.restrictScalars₁₂ k k
      ((TensorProduct.mk R M (M →ₗ[R] R)).compl₁₂ (columnR R M) (rowR R M))).domRestrict₁₂
        (wordsPC k R M).L (wordsPC k R M).R).compr₂ ((tensorEvaluation R M).restrictScalars k)
  have hF (x : (wordsPC k R M).L) (y : (wordsPC k R M).R) :
      F ((wordsPC k R M).π (x ⊗ₜ[k] y)) = f x y := by
    change tensorEvaluation R M (originalColumnRow k R M ((wordsPC k R M).π (x ⊗ₜ[k] y))) =
      tensorEvaluation R M (columnR R M x.val ⊗ₜ[R] rowR R M y.val)
    rw [originalColumnRow_pure]
  have hG (x : (wordsPC k R M).L) (y : (wordsPC k R M).R) :
      G ((wordsPC k R M).π (x ⊗ₜ[k] y)) = f x y := by
    apply LinearMap.ext
    intro m
    change Standard.clip ((wordsPC k R M).bd ((wordsPC k R M).π (x ⊗ₜ[k] y))) m =
      tensorEvaluation R M (columnR R M x.val ⊗ₜ[R] rowR R M y.val) m
    rw [tensorEvaluation_pure]
    exact originalBoundary_rankOne k R M x y m
  have middle (x : (wordsPC k R M).L) (a : (wordsPC k R M).C) (y : (wordsPC k R M).R) :
      f ((wordsPC k R M).LC x a) y = f x ((wordsPC k R M).CR a y) := by
    calc
      _ = F ((wordsPC k R M).π (((wordsPC k R M).LC x a) ⊗ₜ[k] y)) := (hF _ _).symm
      _ = F ((wordsPC k R M).π (x ⊗ₜ[k] ((wordsPC k R M).CR a y))) := congrArg F ((wordsPC k R M).balance x a y)
      _ = _ := hF _ _
  obtain ⟨g, _, unique⟩ := ((wordsPC k R M).balanced_tensor f).mpr middle
  exact LinearMap.congr_fun ((unique F hF).trans (unique G hG).symm) z

theorem originalKernel_mem (z : LinearMap.ker (wordsPC k R M).bd) :
    originalColumnRow k R M z.val ∈
      LinearMap.ker ((tensorEvaluation R M).restrictScalars k) := by
  change tensorEvaluation R M (originalColumnRow k R M z.val) = 0
  calc
    _ = Standard.clip ((wordsPC k R M).bd z.val) := originalBoundary_all k R M z.val
    _ = Standard.clip (0 : Module.End R (R × M)) :=
      congrArg (fun f : Module.End R (R × M) => Standard.clip f) z.property
    _ = 0 := by
      apply LinearMap.ext
      intro m
      rfl

def originalKernelRead : LinearMap.ker (wordsPC k R M).bd →ₗ[k]
    LinearMap.ker ((tensorEvaluation R M).restrictScalars k) where
  toFun z := ⟨originalColumnRow k R M z.val, originalKernel_mem k R M z⟩
  map_add' x y := Subtype.ext ((originalColumnRow k R M).map_add x.val y.val)
  map_smul' c x := Subtype.ext ((originalColumnRow k R M).map_smul c x.val)

#print axioms originalBoundary_all
#print axioms originalKernelRead

#print axioms originalColumnRow_sandwich
#print axioms originalBoundary_rankOne
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalColumnRowPC
