import HigherReconstruction.DiagonalNormalProject
import HigherReconstruction.DiagonalNormalExterior
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

variable {Q : Pieces k A}

theorem detect_length {f : Full P d} (h : f n ≠ 0) (Q : Pieces k A) :
    ∃ (e : Fin n → ℤ) (v : Fin n → A), (∀ i, v i ∈ Q.G (e i)) ∧
      (readLarge (regular P) d f n).val (letterTensor v) ≠ 0 := by
  by_contra! w
  apply h
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  refine (large Q n).all (fun x => (f n).val x = (0:A)) z ?_ (map_zero _) ?_
  · intro p x hx
    suffices (f n).val x ∈ (⊥ : Submodule k A) by rwa [Submodule.mem_bot] at this
    refine Q.byAtom (f n).val _ hx ?_
    intro a v b i e j _ hv _ _
    have ht := w e v hv
    rw [readLarge_at] at ht
    rw [Submodule.mem_bot]
    refine P.all (fun u => (f n).val (term u v b) = 0) a ?_ ?_ ?_
    · intro q u hu
      have hf : EMap (large P n) (regular P) d (f n).val := Complex.atLength f n
      have eq : (f n).val (term u v b) = parity k (d*q) •
          (u*((f n).val (outer 1 (letterTensor v) 1)*b)) := by
        rw [term,← large_pure P];exact hf.outside hu _ _
      rw [eq,ht,zero_mul,mul_zero,smul_zero]
    · simp [term,outer]
    · intro u b' hu hb
      rw [term,outer,TensorProduct.add_tmul,map_add]
      exact (congrArg₂ (·+·) hu hb).trans (zero_add _)
  · intro u v hu hv;rw [map_add,hu,hv,add_zero]

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

def possible (I : Type) [Fintype I] (n : ℕ) : Finset ℤ :=
  (range (Fintype.card I * n + Fintype.card I + 1)).image
    (fun i : ℕ => (i:ℤ)-((Fintype.card I:ℤ)*n))

omit [DecidableEq I] in
theorem mem_possible {α : ℤ} : α ∈ possible I n ↔
    -((Fintype.card I:ℤ)*n) ≤ α ∧ α ≤ (Fintype.card I:ℤ) := by
  rw [possible,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [mem_range] at hi
    rw [← Nat.cast_mul]
    omega
  · rintro ⟨hl,hu⟩
    rw [← Nat.cast_mul] at hl
    refine ⟨(α+((Fintype.card I*n:ℕ):ℤ)).toNat,?_,?_⟩
    · rw [mem_range];omega
    · rw [← Nat.cast_mul];omega

theorem change_bound {f : Full (evenBar k I) d} {α : ℤ}
    (h : HasChange (exteriorBar k I) α f) (ne : f n ≠ 0) :
    α ∈ possible I n := by
  obtain ⟨e,v,hv,hw⟩ := detect_length ne (exteriorBar k I)
  have bound (i : Fin n) : 0 ≤ e i ∧ e i ≤ (Fintype.card I:ℤ) := by
    apply exterior_range (hv i)
    intro hz
    apply hw
    have ht : letterTensor (k:=k) v = 0 := by
      apply (PiTensorProduct.tprod k).map_coord_zero i
      rw [hz,map_zero]
    rw [ht,map_zero]
  have suml := Finset.sum_nonneg (s:=univ) fun i _ => (bound i).1
  have sumh : (∑ i, e i) ≤ (Fintype.card I:ℤ)*n := by
    calc
      _ ≤ ∑ _ : Fin n,(Fintype.card I:ℤ) := sum_le_sum fun i _ => (bound i).2
      _ = _ := by simp [mul_comm]
  rw [readLarge_at] at hw
  have hw' : term 1 v 1 ∈ (exteriorBar k I).grade n (width e) :=
    (exteriorBar k I).atom (exteriorBar k I).unit hv (exteriorBar k I).unit (by simp)
  have wo := exterior_range (h n hw') hw
  rw [show width e=(∑ i,e i)-(n:ℤ) by simp [width,sum_sub_distrib]] at wo
  rw [mem_possible]
  omega

theorem weight_length {f : Full (evenBar k I) d} {α M w : ℤ}
    (h : HasChange (exteriorBar k I) α f) (ne : f n ≠ 0)
    (eq : -M*(d-(n:ℤ))+α=w) :
    (M-(Fintype.card I:ℤ))*(n:ℤ) ≤ w+M*d := by
  have b := (mem_possible.mp (change_bound h ne)).1
  nlinarith

#print axioms detect_length
#print axioms change_bound
#print axioms weight_length
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
