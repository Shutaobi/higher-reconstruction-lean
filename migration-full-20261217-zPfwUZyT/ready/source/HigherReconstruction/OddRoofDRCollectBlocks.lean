import HigherReconstruction.OddRoofDRBlocks

/-! Finite ordered Taylor components on the actual graded spaces.
These are the explicit partition sums, prior to a symmetric-range
or full coproduct assertion. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1000000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

namespace Stage
namespace Shift
namespace Homogeneous
namespace Collector

open Bang (Cell totalD totalR)
open Grid.Sym (inversions)
open scoped DirectSum

variable {n m : ℕ}
abbrev Cut (n m : ℕ) :=
  {sz : Fin m → Fin (n+1) //
    (∀ j, 0 < (sz j).val) ∧ (∑ j, (sz j).val) = n}

noncomputable instance : Fintype (Cut n m) := Fintype.ofFinite _

def sizes (c : Cut n m) (j : Fin m) : ℕ := (c.val j).val

theorem sizes_pos (c : Cut n m) (j : Fin m) : 0 < sizes c j := c.property.1 j

def unfoldCut (c : Cut n m) : Cell (sizes c) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr c.property.2)

def readIndex (c : Cut n m) (π : Equiv.Perm (Fin n)) :
    Cell (sizes c) ≃ Fin n :=
  (unfoldCut c).trans π

def internal (k : Type) [Field k] (c : Cut n m) : k :=
  (∏ j : Fin m, ((sizes c j).factorial : k))⁻¹

theorem cut_le (c : Cut n m) : m ≤ n := by
  rw [← c.property.2]
  simpa using (sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin m))) => sizes_pos c j) :
    (∑ i : Fin m, (1:ℕ)) ≤ ∑ i : Fin m, sizes c i)

abbrev Out (P : Palette k I) (W : ℕ) :=
  ⨁ p : ℤ, ↥(tail P .even (W:ℤ) 1 (p+1))

variable (T : Series P W) (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)
  (c : Cut n m) (π : Equiv.Perm (Fin n))

abbrev D (t : Cell (sizes c)) : ℤ := degree (readIndex c π t)
abbrev R (t : Cell (sizes c)) : ℤ := rate (readIndex c π t)

include hr in
theorem block_pos (j : Fin m) :
    1 ≤ totalR (sizes c) (R rate c π) j := by
  have le : (∑ t : Fin (sizes c j), (1:ℤ)) ≤
      ∑ t : Fin (sizes c j), R rate c π ⟨j,t⟩ :=
    sum_le_sum fun t _ => hr _
  have s : (∑ t : Fin (sizes c j), (1:ℤ)) = (sizes c j:ℤ) := by simp
  rw [s] at le
  have h : 1 ≤ (sizes c j:ℤ) := by exact_mod_cast sizes_pos c j
  exact h.trans le

def includeBlock (j : Fin m) :
    Bang.Output (sizes c) (D degree c π) (R rate c π) P W j →ₗ[k] Out P W :=
  (DirectSum.lof k ℤ (fun p => ↥(tail P .even (W:ℤ) 1 (p+1))) (totalD (sizes c) (D degree c π) j)).comp
    (Submodule.inclusion (tail_mono P (block_pos rate hr c π j)))

def transpose :
    (⨂[k] i, Piece k I W degree rate i) →ₗ[k]
      (⨂[k] t, Bang.Input (sizes c) (D degree c π) (R rate c π) k I W t) :=
  (PiTensorProduct.reindex k (Piece k I W degree rate) (readIndex c π).symm).toLinearMap

omit [Fintype I] [CharZero k] in
theorem transpose_at (x : ∀ i, Piece k I W degree rate i) :
    transpose (W:=W) degree rate c π (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (fun t => x (readIndex c π t)) :=
  PiTensorProduct.reindex_tprod _ x

def term :
    (⨂[k] i, Piece k I W degree rate i) →ₗ[k] ⨂[k] (_ : Fin m), Out P W :=
  (PiTensorProduct.map (includeBlock (P:=P) (W:=W) degree rate hr c π)).comp
    ((Bang.expandBlocks (sizes c) (D degree c π) (R rate c π) T (fun t => hr (readIndex c π t))).comp
      (transpose (W:=W) degree rate c π))

omit [CharZero k] in
theorem term_at (x : ∀ i, Piece k I W degree rate i) :
    term T degree rate hr c π (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (fun j =>
        includeBlock (P:=P) (W:=W) degree rate hr c π j
          (Bang.rows (sizes c) (D degree c π) (R rate c π) T (fun t => hr (readIndex c π t))
            (fun t => x (readIndex c π t)) j)) := by
  simp only [term,LinearMap.comp_apply]
  rw [transpose_at,Bang.expandBlocks_at,PiTensorProduct.map_tprod]

def component (m : ℕ) :
    (⨂[k] i, Piece k I W degree rate i) →ₗ[k] ⨂[k] (_ : Fin m), Out P W :=
  ∑ c : Cut n m, ∑ π : Equiv.Perm (Fin n),
    (Weight.χ k (inversions degree π) * internal k c) • term T degree rate hr c π

omit [CharZero k] in
theorem empty {m : ℕ} (h : n < m) :
    component T degree rate hr m = 0 := by
  letI : IsEmpty (Cut n m) := ⟨fun c => (not_lt_of_ge (cut_le c)) h⟩
  simp [component]

open Grid.Sym (sign_cocycle)

omit [CharZero k] in
theorem term_rotate (σ : Equiv.Perm (Fin n)) (x : ∀ i, Piece k I W degree rate i) :
    term T (degree ∘ σ) (rate ∘ σ) (fun i => hr (σ i)) c π
      (PiTensorProduct.tprod k (fun i => x (σ i))) =
    term T degree rate hr c (σ * π) (PiTensorProduct.tprod k x) := by
  rw [term_at,term_at]
  rfl

omit [CharZero k] in
theorem fold_rotate (m : ℕ) (σ : Equiv.Perm (Fin n))
    (x : ∀ i, Piece k I W degree rate i) :
    component T degree rate hr m (PiTensorProduct.tprod k x) =
      Weight.χ k (inversions degree σ) •
        component T (degree ∘ σ) (rate ∘ σ) (fun i => hr (σ i)) m
          (PiTensorProduct.tprod k (fun i => x (σ i))) := by
  simp only [component,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have e := Equiv.sum_comp (Equiv.mulLeft σ)
    (fun π => (Weight.χ k (inversions degree π) * internal k c) •
      term T degree rate hr c π (PiTensorProduct.tprod k x))
  rw [← e]
  apply Finset.sum_congr rfl
  intro π _
  rw [term_rotate]
  have e' : (Equiv.mulLeft σ) π = σ * π := rfl
  rw [e',sign_cocycle,mul_assoc,mul_smul]

def repeated (n : ℕ) (x : Weight.Pos k I W 1) :
    (i : Fin n) → Piece k I W (fun _ : Fin n => 0) (fun _ => 1) i :=
  fun _ => x

def repeatedBlock (x : Weight.Pos k I W 1) : ⨂[k] (_ : Fin m), Out P W :=
  term T (fun _ : Fin n => 0) (fun _ => 1) (fun _ => le_rfl) c 1
    (PiTensorProduct.tprod k (repeated n x))

omit [CharZero k] in
theorem repeated_term (x : Weight.Pos k I W 1) :
    term T (fun _ : Fin n => 0) (fun _ => 1) (fun _ => le_rfl) c π
      (PiTensorProduct.tprod k (repeated n x)) = repeatedBlock T c x := by
  rw [repeatedBlock,term_at,term_at]
  rfl

theorem inversions_zero (π : Equiv.Perm (Fin n)) :
    inversions (fun _ : Fin n => (0:ℤ)) π = 0 := by
  simp [inversions,Grid.Sym.tick]

theorem repeated_factorial (m : ℕ) (x : Weight.Pos k I W 1) :
    ((n.factorial:k)⁻¹) •
        component T (fun _ : Fin n => 0) (fun _ => 1) (fun _ => le_rfl) m
          (PiTensorProduct.tprod k (repeated n x)) =
      ∑ c : Cut n m, internal k c • repeatedBlock T c x := by
  simp only [component,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [repeated_term,inversions_zero,show Weight.χ k 0 = 1 by simp [Weight.χ],
    one_mul]
  rw [← Finset.smul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

def oneCut (n : ℕ) (hn : 0<n) : Cut n 1 :=
  ⟨fun _ => ⟨n,Nat.lt_succ_self _⟩,fun _ => hn,by simp⟩

theorem one_unique (hn : 0<n) (c : Cut n 1) :
    c = oneCut n hn := by
  apply Subtype.ext
  funext j
  rw [show j = 0 from Subsingleton.elim _ _]
  apply Fin.ext
  simpa [oneCut] using c.property.2

theorem readIndex_one (hn : 0<n) (π : Equiv.Perm (Fin n))
    (t : Fin n) : readIndex (oneCut n hn) π ⟨0,t⟩ = π t := by
  apply congrArg π
  apply Fin.ext
  simp only [unfoldCut,Equiv.trans_apply,finCongr_apply,Fin.coe_cast]
  exact finSigmaFinEquiv_one (n:=sizes (oneCut n hn)) ⟨0,t⟩

def strip : Out P W →ₗ[k] Arrays P :=
  DirectSum.toModule k ℤ (Arrays P) (fun p => Submodule.subtype (tail P .even (W:ℤ) 1 (p+1)))

def core : (⨂[k] (_ : Fin 1), Out P W) →ₗ[k] Arrays P :=
  (strip (P:=P) (W:=W)).comp (PiTensorProduct.subsingletonEquiv (0:Fin 1)).toLinearMap

omit [CharZero k] in
theorem strip_block (j : Fin m)
    (x : Bang.Output (sizes c) (D degree c π) (R rate c π) P W j) :
    strip (P:=P) (W:=W) (includeBlock degree rate hr c π j x) = x.val := by
  rw [includeBlock,LinearMap.comp_apply,strip,DirectSum.toModule_lof]
  rfl

omit [CharZero k] in
theorem core_term (hn : 0<n) (x : ∀ i, Piece k I W degree rate i) :
    core (P:=P) (W:=W) (term T degree rate hr (oneCut n hn) π (PiTensorProduct.tprod k x)) =
      eval T (List.ofFn (fun i => (degree (π i),(x (π i)).val))) := by
  rw [term_at]
  unfold core
  rw [LinearMap.comp_apply]
  change strip (PiTensorProduct.subsingletonEquiv (0:Fin 1) (PiTensorProduct.tprod k _)) = _
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod,strip_block]
  change eval T (List.ofFn (fun t : Fin n =>
    (degree (readIndex (oneCut n hn) π ⟨0,t⟩),(x (readIndex (oneCut n hn) π ⟨0,t⟩)).val))) = _
  apply congrArg (fun f : Fin n → Letter k I => eval T (List.ofFn f))
  funext t
  exact congrArg (fun j => (degree j,(x j).val)) (readIndex_one hn π t)

theorem exact_core (h : Swap T) (hn : 0<n) (x : ∀ i, Piece k I W degree rate i) :
    core (P:=P) (W:=W) (component T degree rate hr 1 (PiTensorProduct.tprod k x)) =
      eval T (words degree rate x) := by
  have e : (univ : Finset (Cut n 1)) = {oneCut n hn} := by
    ext c
    simp [one_unique hn c]
  simp only [component,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,e,sum_singleton]
  have hval : ∀ π : Equiv.Perm (Fin n),
      (Weight.χ k (inversions degree π) * internal k (oneCut n hn)) •
        core (term T degree rate hr (oneCut n hn) π (PiTensorProduct.tprod k x)) =
      ((n.factorial:k)⁻¹) • eval T (words degree rate x) := by
    intro π
    rw [core_term,mul_comm,mul_smul]
    have p : eval T (words degree rate x) =
        Weight.χ k (inversions degree π) •
          eval T (List.ofFn (fun i => (degree (π i),(x (π i)).val))) :=
      eval_perm T h π (fun i => (degree i,(x i).val))
        (fun i => Weight.space_mono (hr i) (x i).property)
    rw [← p]
    simp [internal,sizes,oneCut]
  simp only [hval,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul k]
  exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) _

omit [CharZero k] in
theorem block_output_covariance (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    component T degree rate hr m =
      Weight.χ k (inversions degree σ.symm) •
        (component T (degree ∘ σ.symm) (rate ∘ σ.symm) (fun i => hr (σ.symm i)) m).comp
          (PiTensorProduct.reindex k (Piece k I W degree rate) σ).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply,LinearMap.smul_apply,LinearMap.comp_apply]
  have e : ((PiTensorProduct.reindex k (Piece k I W degree rate) σ).toLinearMap)
      (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (fun i => x (σ.symm i)) :=
    PiTensorProduct.reindex_tprod σ x
  exact (fold_rotate T degree rate hr m σ.symm x).trans
    (congrArg (fun y => Weight.χ k (inversions degree σ.symm) •
      component T (degree ∘ σ.symm) (rate ∘ σ.symm) (fun i => hr (σ.symm i)) m y) e.symm)

theorem total_shuffle {V : Type*} [AddCommMonoid V] (d : Fin n → V) :
    (∑ j : Fin m, ∑ t : Fin (sizes c j), d (readIndex c π ⟨j,t⟩)) = ∑ i, d i := by
  rw [← Fintype.sum_sigma']
  exact Equiv.sum_comp (readIndex c π) d

theorem total_weight : (∑ j, totalR (sizes c) (R rate c π) j) = ∑ i, rate i :=
  total_shuffle c π rate

theorem total_degree : (∑ j, totalD (sizes c) (D degree c π) j) = ∑ i, degree i :=
  total_shuffle c π degree

#print axioms block_output_covariance
#print axioms total_weight
#print axioms total_degree

#print axioms core_term
#print axioms exact_core

#print axioms term_rotate
#print axioms fold_rotate
#print axioms repeated_term
#print axioms inversions_zero
#print axioms repeated_factorial

#print axioms unfoldCut
#print axioms readIndex
#print axioms term_at
#print axioms empty
end Collector
end Homogeneous
end Shift
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
