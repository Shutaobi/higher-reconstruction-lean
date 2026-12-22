import HigherReconstruction.HHBarCharSpliceSeries
import HigherReconstruction.HHBarCharPolyRestriction

/-! Specialization of a general pointwise-polynomial input on the
untwisted object. No global cutoff on its coefficient degrees. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
open Prism K.Polys
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D}
variable [Infinite k] {r : ℕ}
set_option maxHeartbeats 900000

variable (x : PolyZ D p)


omit [Infinite k] in
theorem source_read (w : List A) :
    (fun t => symbol (x.specialize t) (word w)) =
      sections k (L k A) (x.co.readPolynomial w) := by
  funext t
  change read (x.specialize t).val w = _
  change read (pack g p (x.co.specialized t)) w = _
  rw [pack_read]
  rfl

theorem source_coeff (w : List A) (r : ℕ) :
    extract k (L k A) r (fun t => symbol (x.specialize t) (word w)) =
      symbol (x.z r) (word w) := by
  rw [source_read,extract_section]
  rfl

omit [Infinite k] in
theorem poly_symbol (v : V k A) :
    Poly (fun t => symbol (x.specialize t) v) := by
  induction v using word_ind with
  | zero => simp only [map_zero]; exact Poly.zero
  | add u v h j => simp only [map_add]; exact h.add j
  | smul c u h => simp only [map_smul]; exact poly_map (c • LinearMap.id) h
  | basis w => exact ⟨x.co.readPolynomial w,(source_read x w).symm⟩

omit [Infinite k] in
theorem poly_eval (v : V k A) :
    Poly (fun t => coeval (x.specialize t) v) := by
  induction v using by_first with
  | zero => simp only [map_zero]; exact Poly.zero
  | add u v h j => simp only [map_add]; exact h.add j
  | smul c u h => simp only [map_smul]; exact poly_map (c • LinearMap.id) h
  | empty => simp only [coeval,evaluate,first_one]; exact Poly.zero
  | cons a w =>
    induction w using by_last with
    | zero => simp only [mul_zero,map_zero]; exact Poly.zero
    | add u v h j => simp only [mul_add,map_add]; exact h.add j
    | smul c u h => simp only [mul_smul_comm,map_smul]; exact poly_map (c • LinearMap.id) h
    | empty =>
      simp only [coeval,evaluate,first_letter,LinearMap.compl₁₂_apply,last_one,map_zero]
      exact Poly.zero
    | snoc w b =>
      simp only [← mul_assoc,coeval,eval_cell]
      exact poly_map (D.mul (θ g (p+1) a))
        (poly_map (D.mul.flip (θ g 1 b)) (poly_symbol x w))

omit [Infinite k] in
theorem vary {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (H : k → M →ₗ[k] N) (h : ∀ a, Poly (fun t => H t a))
    {f : k → M} (hf : Poly f) : Poly (fun t => H t (f t)) := by
  obtain ⟨u,rfl⟩ := hf
  induction u using PolynomialModule.induction_linear with
  | zero => simp only [map_zero,Pi.zero_apply]; exact Poly.zero
  | add a b ha hb => simp only [map_add,Pi.add_apply]; exact ha.add hb
  | single i m =>
    simp only [apply_sections,PolynomialModule.eval_single,map_smul]
    exact poly_pow (h m) i

#print axioms vary
#print axioms source_coeff
#print axioms poly_eval
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
