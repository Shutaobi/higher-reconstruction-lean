import HigherReconstruction.OddRoofDRSourcePair
import HigherReconstruction.OddRoofPowerFactor

/-! Actual signed once-per-pair insertion on the uniform positive-depth
graded source tensor. This is not yet a coderivation on a symmetric
coalgebra. The contracted head can be read before dropping its deeper tail. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open DiscChart Finset
open scoped DirectSum TensorProduct Classical
open Grid.Sym (inversions Ordered extract unshuffle ordered extract_unshuffle)
open Grid.Sym.Power.Slice (Cuts)
open Collector
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {W : ℕ}
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 120000

local notation "A" => V (k:=k) (I:=I) (W:=W)
local notation "B" => G (k:=k) (I:=I) (W:=W)
abbrev S (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (r : ℤ) (n : ℕ) :=
  TargetAction.Tensor (k:=k) (Mixed.Grade k I W r) n
local notation "S₀" => S k I W

def split (r : ℤ) (a b : ℕ) : S₀ r (a+b) ≃ₗ[k] S₀ r a ⊗[k] S₀ r b :=
  OrderedSplit.along (fun _ : Fin (a+b) => A r) finSumFinEquiv

omit [Fintype I] in
theorem split_at (r : ℤ) (a b : ℕ) (x : Fin (a+b) → A r) :
    split r a b (PiTensorProduct.tprod k x) =
      (PiTensorProduct.tprod k (fun i => x (Fin.castAdd b i))) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun i => x (Fin.natAdd a i)) := by
  simpa only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right] using
    (OrderedSplit.along_at (fun _ : Fin (a+b) => A r) finSumFinEquiv x)

def single (r : ℤ) : S₀ r 1 ≃ₗ[k] A r :=
  PiTensorProduct.subsingletonEquiv (0 : Fin 1)

def firstPair (o : Weight.Labels I) (r s : ℤ) :
    A r ⊗[k] A s →ₗ[k] A (r+s) :=
  TensorProduct.lift (graded o r s)

theorem firstPair_at (o : Weight.Labels I) (r s : ℤ) (x : A r) (y : A s) :
    firstPair o r s (x ⊗ₜ[k] y) = graded o r s x y :=
  TensorProduct.lift.tmul _ _

def two (o : Weight.Labels I) : S₀ 1 2 →ₗ[k] A 2 :=
  (firstPair o 1 1).comp ((TensorProduct.map (single 1).toLinearMap (single 1).toLinearMap).comp
    (split 1 1 1).toLinearMap)

theorem two_at (o : Weight.Labels I) (x : Fin 2 → A 1) :
    two o (PiTensorProduct.tprod k x) = graded o 1 1 (x 0) (x 1) := by
  change firstPair o 1 1 (TensorProduct.map (single 1).toLinearMap (single 1).toLinearMap
    (split 1 1 1 (PiTensorProduct.tprod k x))) = _
  rw [split_at,TensorProduct.map_tmul]
  change firstPair o 1 1 ((single 1 (PiTensorProduct.tprod k _)) ⊗ₜ[k]
    single 1 (PiTensorProduct.tprod k _)) = _
  rw [firstPair_at]
  simp only [single,PiTensorProduct.subsingletonEquiv_apply_tprod]; rfl

def head (o : Weight.Labels I) (n : ℕ) :
    S₀ 1 (2+n) →ₗ[k] A 2 ⊗[k] S₀ 1 n :=
  (TensorProduct.map (two o) LinearMap.id).comp (split 1 2 n).toLinearMap

theorem head_at (o : Weight.Labels I) (n : ℕ) (x : Fin (2+n) → A 1) :
    head o n (PiTensorProduct.tprod k x) =
      (graded o 1 1 (x (Fin.castAdd n 0)) (x (Fin.castAdd n 1))) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun i => x (Fin.natAdd 2 i)) := by
  simp only [head,LinearMap.comp_apply,LinearEquiv.coe_coe,split_at,TensorProduct.map_tmul,
    LinearMap.id_apply,two_at]

def weaken (r s : ℤ) (h : s ≤ r) : A r →ₗ[k] A s :=
  DirectSum.toModule k ℤ _ (fun p =>
    (Mixed.includeGrade s p).comp (Submodule.inclusion (Weight.space_mono h)))

omit [Fintype I] in
theorem weaken_at (r s : ℤ) (h : s ≤ r) (p : ℤ) (x : B r p) :
    weaken r s h (Mixed.includeGrade r p x) =
      Mixed.includeGrade s p (⟨x.val,Weight.space_mono h x.property⟩ : B s p) :=
  DirectSum.toModule_lof k p x

def prepend (n : ℕ) : A 2 ⊗[k] S₀ 1 n →ₗ[k] S₀ 1 (1+n) :=
  (split 1 1 n).symm.toLinearMap.comp
    (TensorProduct.map ((single 1).symm.toLinearMap.comp (weaken 2 1 (by omega))) LinearMap.id)

omit [Fintype I] in
theorem prepend_at (n : ℕ) (a : A 2) (x : Fin n → A 1) :
    prepend n (a ⊗ₜ[k] PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (Fin.append (fun _ : Fin 1 => weaken 2 1 (by omega) a) x) := by
  apply (split 1 1 n).injective
  simp only [prepend,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul,LinearMap.id_apply,single,PiTensorProduct.subsingletonEquiv_symm_apply,
    split_at,Fin.append_left,Fin.append_right]

def contracted (o : Weight.Labels I) (n : ℕ) : S₀ 1 (2+n) →ₗ[k] S₀ 1 (1+n) :=
  (prepend n).comp (head o n)

theorem contracted_at (o : Weight.Labels I) (n : ℕ) (x : Fin (2+n) → A 1) :
    contracted o n (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (Fin.append (fun _ : Fin 1 =>
        weaken 2 1 (by omega) (graded o 1 1 (x (Fin.castAdd n 0)) (x (Fin.castAdd n 1))))
        (fun i => x (Fin.natAdd 2 i))) := by
  rw [contracted,LinearMap.comp_apply,head_at,prepend_at]

def choosePair (o : Weight.Labels I) {n : ℕ} (τ : Cuts 2 n) : S₀ 1 (2+n) →ₗ[k] S₀ 1 (1+n) :=
  (contracted o n).comp (TargetAction.act (B 1) τ.val)

def piece (o : Weight.Labels I) {n : ℕ} (τ : Cuts 2 n)
    (d : Fin (2+n) → ℤ) (x : ∀ i, B 1 (d i)) : A 2 :=
  Mixed.includeGrade 2 (d (τ.val (Fin.castAdd n 0)) + d (τ.val (Fin.castAdd n 1)) + 1)
    (onGrade o 1 1 _ _ (x (τ.val (Fin.castAdd n 0))) (x (τ.val (Fin.castAdd n 1))))

theorem choosePair_at (o : Weight.Labels I) {n : ℕ} (τ : Cuts 2 n)
    (d : Fin (2+n) → ℤ) (x : ∀ i, B 1 (d i)) :
    choosePair o τ (TargetAction.pure (B 1) d x) =
      Weight.χ k (inversions d τ.val) •
        PiTensorProduct.tprod k
          (Fin.append (fun _ : Fin 1 => weaken 2 1 (by omega) (piece o τ d x))
            (fun i => Mixed.includeGrade 1 (d (τ.val (Fin.natAdd 2 i))) (x (τ.val (Fin.natAdd 2 i))))) := by
  rw [choosePair,LinearMap.comp_apply,TargetAction.act_at,map_smul,TargetAction.pure,contracted_at]
  simp only [TargetAction.letter,Function.comp_apply]
  have e := graded_at o (r:=1) (s:=1) (x (τ.val (Fin.castAdd n 0))) (x (τ.val (Fin.castAdd n 1)))
  exact congrArg (fun a : A 2 => Weight.χ k (inversions d τ.val) • PiTensorProduct.tprod k
    (Fin.append (fun _ : Fin 1 => weaken 2 1 (by omega) a)
      (fun i => Mixed.includeGrade 1 (d (τ.val (Fin.natAdd 2 i))) (x (τ.val (Fin.natAdd 2 i)))))) e

def Q₂ (o : Weight.Labels I) (n : ℕ) : S₀ 1 (2+n) →ₗ[k] S₀ 1 (1+n) :=
  ∑ τ : Cuts 2 n, choosePair o τ

theorem Q₂_at (o : Weight.Labels I) {n : ℕ} (d : Fin (2+n) → ℤ) (x : ∀ i, B 1 (d i)) :
    Q₂ o n (TargetAction.pure (B 1) d x) =
      ∑ τ : Cuts 2 n, Weight.χ k (inversions d τ.val) •
        PiTensorProduct.tprod k
          (Fin.append (fun _ : Fin 1 => weaken 2 1 (by omega) (piece o τ d x))
            (fun i => Mixed.includeGrade 1 (d (τ.val (Fin.natAdd 2 i))) (x (τ.val (Fin.natAdd 2 i))))) := by
  simp only [Q₂,LinearMap.sum_apply,choosePair_at]

omit [Fintype I] [DecidableEq I] in
def pairIndex (n : ℕ) : Cuts 2 n ≃ {u : Finset (Fin (2+n)) // u.card = 2} where
  toFun τ := ⟨extract 2 τ.val,τ.property.card⟩
  invFun u := ⟨unshuffle u.val,by simpa only [u.property] using ordered u.val⟩
  left_inv τ := Subtype.ext τ.property.recover
  right_inv u := Subtype.ext (by
    simpa only [u.property] using extract_unshuffle u.val)

omit [Fintype I] in
theorem pair_sign {n : ℕ} (τ : Cuts 2 n) (d : Fin (2+n) → ℤ) (x : ∀ i, B 1 (d i)) :
    Weight.χ k (inversions d τ.val) =
      Shift.sign (fun i => (d i,(x i).val)) (extract 2 τ.val) := by
  rw [Shift.sign,← Grid.Sym.inversion_split d (extract 2 τ.val),τ.property.recover]

theorem degree_sum {n : ℕ} (τ : Cuts 2 n) (d : Fin (2+n) → ℤ) :
    (∑ j, Fin.append
      (fun _ : Fin 1 => d (τ.val (Fin.castAdd n 0)) + d (τ.val (Fin.castAdd n 1)) + 1)
      (fun i => d (τ.val (Fin.natAdd 2 i))) j) = (∑ j, d j)+1 := by
  rw [Fin.sum_univ_add,← Equiv.sum_comp τ.val d,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_one,Fin.sum_univ_two]
  omega

#print axioms pair_sign
#print axioms degree_sum
#print axioms split_at
#print axioms two_at
#print axioms head_at
#print axioms weaken_at
#print axioms prepend_at
#print axioms choosePair_at
#print axioms Q₂_at
#print axioms pairIndex
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair

