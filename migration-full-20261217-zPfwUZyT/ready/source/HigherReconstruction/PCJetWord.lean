import HigherReconstruction.PCCongruence
import HigherReconstruction.PCSnoc

/-!
# Simultaneous reductions of weight-n words respect right adjunction

The R-module quotient of Λ suffices at level zero. There is no need
to pretend that its higher tensor words are tensors over R, nor to
identify an adic completion of Λ⟨h⟩ taken in a single uniform degree.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HigherReconstruction.HAdjoin
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
open HigherReconstruction.CompletedBarFiniteAdic
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) {Λ : Type u}
  [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  (X : Data k Λ)

local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B

variable (I : Ideal R) (j : ℕ)
local notation "mL" => moduleMk k R Λ I j
local notation "mN" => moduleMk k R (N R X) I j
local notation "mM" => moduleMk k R (M R X) I j
local notation "pT" => mapTerm (quotientArrow k R (N R X) I j)

abbrev Jet := Append.Term (ModuleQuot R Λ I j)
  (fun q => Left k R (N R X) I q j ⊗[k] ModuleQuot R (M R X) I j)

def reduce : ∀ n, W n →ₗ[k] Jet R X I j n
  | 0 => mL
  | q+1 => TensorProduct.map (pT q) mM

theorem reduce_zero (a : Λ) : reduce R X I j 0 a = mL a := rfl

theorem reduce_succ (q : ℕ) (x : T q) (y : M R X) :
    reduce R X I j (q+1) (x ⊗ₜ[k] y) = pT q x ⊗ₜ[k] mM y := rfl

theorem reduce_onto (n : ℕ) : Function.Surjective (reduce R X I j n) := by
  cases n with
  | zero => exact moduleMk_surj k R Λ I j
  | succ q =>
    exact TensorProduct.map_surjective (reduction_surj k R (N R X) I q j) (moduleMk_surj k R (M R X) I j)

section Rlinear
omit [Algebra k R] [IsScalarTower k R Λ]

def terminalR : M R X →ₗ[R] Λ →ₗ[R] M R X :=
  LinearMap.mk₂ R (fun y a => ⟨y.val*a,by
      change X.e * (y.val * a) = y.val * a
      rw [← mul_assoc,fixesR]⟩)
    (fun x y a => Subtype.ext (add_mul x.val y.val a))
    (fun r y a => Subtype.ext (smul_mul_assoc r y.val a))
    (fun y a b => Subtype.ext (mul_add y.val a b))
    (fun r y a => Subtype.ext (mul_smul_comm r y.val a))

def cutR : Λ →ₗ[R] N R X where
  toFun a := ⟨a * X.e,by
    change a * X.e * X.e = a * X.e
    rw [mul_assoc,show X.e * X.e = X.e from X.words.he]⟩
  map_add' x y := Subtype.ext (add_mul x y X.e)
  map_smul' r x := Subtype.ext (smul_mul_assoc r x X.e)

def closeR : M R X →ₗ[R] C R X where
  toFun y := ⟨y.val * X.e,by
    constructor
    · change y.val * X.e * X.e = y.val * X.e
      rw [mul_assoc,show X.e * X.e = X.e from X.words.he]
    · change X.e * (y.val * X.e) = y.val * X.e
      rw [← mul_assoc,fixesR]⟩
  map_add' x y := Subtype.ext (add_mul x.val y.val X.e)
  map_smul' r x := Subtype.ext (smul_mul_assoc r x.val X.e)

end Rlinear

theorem act_congr (n : ℕ) {x x' : W n}
    (hx : reduce R X I j n x = reduce R X I j n x')
    {a a' : Λ} (ha : mL a = mL a') :
    reduce R X I j n (act R X a n x) = reduce R X I j n (act R X a' n x') := by
  cases n with
  | zero =>
    change Λ at x x'
    change mL x = mL x' at hx
    exact congrArg₂ (fun x y => Pairing.fiber I (LinearMap.mul R Λ) j x y) hx ha
  | succ q =>
    refine tensor_congr (reduction_surj k R (N R X) I q j) (moduleMk_surj k R (M R X) I j)
      ((reduce R X I j (q+1)).comp (act R X a (q+1)))
      ((reduce R X I j (q+1)).comp (act R X a' (q+1))) ?_ hx
    intro u u' y y' hu hy
    have he : mM (terminal R X a y) = mM (terminal R X a' y') :=
      congrArg₂ (fun x y => Pairing.fiber I (terminalR R X) j x y) hy ha
    change pT q u ⊗ₜ[k] mM (terminal R X a y) = pT q u' ⊗ₜ[k] mM (terminal R X a' y')
    rw [hu,he]

variable (hc : Function.Bijective (scalar R X))

theorem get_congr {y y' : M R X} (hy : mM y = mM y') :
    ringMk k R I j (get R X hc y) = ringMk k R I j (get R X hc y') :=
  ring_congr k I j (quotient_congr k I j
    ((coefficient R X hc).toLinearMap.comp (closeR R X)) hy)

theorem snoc_congr (n : ℕ) {x x' : W n}
    (hx : reduce R X I j n x = reduce R X I j n x') :
    reduce R X I j (n+1) (snoc R X hc n x) = reduce R X I j (n+1) (snoc R X hc n x') := by
  cases n with
  | zero =>
    change Λ at x x'
    change mL x = mL x' at hx
    have he : mN (cut R X x) = mN (cut R X x') := quotient_congr k I j (cutR R X) hx
    change mN (cut R X x) ⊗ₜ[k] mM (eR R X) = mN (cut R X x') ⊗ₜ[k] mM (eR R X)
    rw [he]
  | succ q =>
    refine tensor_congr (reduction_surj k R (N R X) I q j) (moduleMk_surj k R (M R X) I j)
      ((reduce R X I j (q+2)).comp (snoc R X hc (q+1)))
      ((reduce R X I j (q+2)).comp (snoc R X hc (q+1))) ?_ hx
    intro u u' y y' hu hy
    change pT q u ⊗ₜ[k] ringMk k R I j (get R X hc y) ⊗ₜ[k] mM (eR R X) =
      pT q u' ⊗ₜ[k] ringMk k R I j (get R X hc y') ⊗ₜ[k] mM (eR R X)
    rw [hu,get_congr R X I j hc hy]

#print axioms reduce_onto
#print axioms act_congr
#print axioms get_congr
#print axioms snoc_congr
end HigherReconstruction.PCTensor.Words
