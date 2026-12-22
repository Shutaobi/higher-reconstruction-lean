import HigherReconstruction.DiagonalNormalGenerator
import HigherReconstruction.DiagonalNormalComplex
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

def faceTest (d : ℤ) (f : Word k A n →ₗ[k] A) (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A) : A :=
  (∑ i : Fin n, parity k (pre e i + e i.castSucc - 1) • f (letterTensor (collapse i v))) +
  (parity k (d*e 0) • (v 0 * f (letterTensor (rest v))) -
    parity k (width (lead e)) • (f (letterTensor (lead v)) * v (Fin.last n)))

theorem word_extension {f : Word k A n →ₗ[k] Y} {N : Bimodule P Y}
    (hf : f ∈ wordFunction N n d) : EMap (large P n) N d (pad N d f) := by
  have a : (largeFrame P n).Formula d N (pad N d f) f := large_formula N d f
  apply a.graded
  rintro _ _ ⟨e,v,hv,rfl,rfl⟩
  exact hf hv

theorem pad_term (P : Pieces k A) (d : ℤ) (f : Word k A n →ₗ[k] A)
    {a : A} (ha : a ∈ P.G r) (v : Fin n → A) (b : A) :
    pad (regular P) d f (term a v b) =
      parity k (d*r) • (a * (f (letterTensor v) * b)) :=
  pad_apply _ _ _ ha _ b

theorem faceTest_eq (P : Pieces k A) (d : ℤ) (f : Word k A n →ₗ[k] A)
    {e : Fin (n+1) → ℤ} {v : Fin (n+1) → A} (hv : ∀ i, v i ∈ P.G (e i)) :
    pad (regular P) d f (delta P.sign n (term 1 v 1)) = faceTest d f e v := by
  rw [P.pure e v hv,faces,map_add,map_sum,map_sub,faceTest]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [merge_form,map_smul,pad_term P d f P.unit,mul_one,one_mul,mul_zero,show parity k 0=1 by simp [parity],one_smul]
  · rw [start,finish,map_smul,pad_term P d f (hv 0),pad_term P d f P.unit,mul_one,one_mul,
      mul_zero,show parity k 0=1 by simp [parity],one_smul]

theorem closed_of_faceTest {f : Word k A n →ₗ[k] A}
    (hf : f ∈ wordFunction (regular P) n d)
    (zero : ∀ (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A),
      (∀ i, v i ∈ P.G (e i)) → faceTest d f e v = 0) :
    (pad (regular P) d f).comp (delta P.sign n) = 0 := by
  have h := (word_extension hf).comp (delta_degree P n) (by omega : 1+d=d+1)
  apply LinearMap.ext
  intro z
  change pad (regular P) d f (delta P.sign n z) = 0
  refine (large P (n+1)).all (fun x => pad (regular P) d f (delta P.sign n x) = 0) z ?_ ?_ ?_
  · intro p x hx
    suffices q : P.grade (n+1) p ≤ LinearMap.ker ((pad (regular P) d f).comp (delta P.sign n)) from q hx
    apply Submodule.span_le.mpr
    rintro _ ⟨a,v,b,r,e,s,ha,hv,_,_,rfl⟩
    change ((pad (regular P) d f).comp (delta P.sign n)) (outer a (letterTensor v) b) = 0
    rw [← large_pure P,h.outside ha,LinearMap.comp_apply,faceTest_eq P _ _ hv,zero e v hv,
      map_zero,map_zero,smul_zero]
  · simp
  · intro x y hx hy;rw [map_add,map_add,hx,hy,add_zero]

theorem closed_iff_faceTest {f : Word k A n →ₗ[k] A}
    (hf : f ∈ wordFunction (regular P) n d) :
    (pad (regular P) d f).comp (delta P.sign n) = 0 ↔
      ∀ (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A),
      (∀ i, v i ∈ P.G (e i)) → faceTest d f e v = 0 := by
  refine ⟨?_,closed_of_faceTest hf⟩
  intro h e v hv
  rw [← faceTest_eq P d f hv]
  exact LinearMap.congr_fun h _

#print axioms faceTest_eq
#print axioms closed_iff_faceTest
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
