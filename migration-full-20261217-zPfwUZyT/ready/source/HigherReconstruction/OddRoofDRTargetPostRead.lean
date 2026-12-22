import HigherReconstruction.OddRoofDRSingletonGrade
import HigherReconstruction.OddRoofDRFiniteCoproduct

/-! The shifted post read from the actual target length-two fixed range.
The length-two norm is unnormalized; apply exactly one half after the
ordered bracket. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetPost
open Finset DiscChart CutFactor
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Grid.Sym.Power.Slice (Cuts)
open scoped DirectSum TensorProduct Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 110000
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W n : ℕ}

def pairRead : OutPair (P:=P) (W:=W) 1 1 →ₗ[k] Arrays P :=
  strip.comp ((TargetPair.weaken P W 2 1 (by omega)).comp
    ((TensorProduct.lift (TargetPair.graded P W 1 1)).comp
      (TensorProduct.map (TargetPair.single P W).toLinearMap (TargetPair.single P W).toLinearMap)))

theorem pairRead_at (a b : TargetAction.OutTensor (k:=k) P W 1) {p q : ℤ}
    (x : TargetPair.G P W 1 p) (y : TargetPair.G P W 1 q)
    (hx : TargetPair.single P W a = TargetPair.letter P W 1 p x)
    (hy : TargetPair.single P W b = TargetPair.letter P W 1 q y) :
    pairRead (a ⊗ₜ[k] b) = Weight.χ k p • br P .even (p+1) (q+1) x.val y.val := by
  change strip ((TargetPair.weaken P W 2 1 (by omega))
    ((TensorProduct.lift (TargetPair.graded P W 1 1))
      (TensorProduct.map (TargetPair.single P W).toLinearMap
        (TargetPair.single P W).toLinearMap (a ⊗ₜ[k] b)))) = _
  rw [TensorProduct.map_tmul,LinearEquiv.coe_coe,hx,hy,TensorProduct.lift.tmul,
    TargetPair.graded_at]
  change strip ((TargetPair.weaken P W 2 1 (by omega))
    (TargetPair.letter P W 2 (p+q+1) (TargetPair.onGrade P W 1 1 p q x y))) = _
  rw [TargetPair.weaken_at P W 2 1 (by omega) (p+q+1) (TargetPair.onGrade P W 1 1 p q x y)]
  rw [TargetPair.letter,strip,DirectSum.toModule_lof]
  exact TargetPair.onGrade_at P W x y

variable [CharZero k]
variable (T : Series P W) (h : Swap T)
  (d r : Fin n → ℤ) (hr : ∀ i, 1 ≤ r i) (x : ∀ i, Piece k I W d r i)

include h in
theorem two_components {a b : ℕ} (f : Fin a → Fin n) (g : Fin b → Fin n)
    (ha : 0<a) (hb : 0<b) :
    pairRead
      (component T (d ∘ f) (r ∘ f) (fun i => hr (f i)) 1 (PiTensorProduct.tprod k (fun i => x (f i)))
        ⊗ₜ[k]
       component T (d ∘ g) (r ∘ g) (fun i => hr (g i)) 1 (PiTensorProduct.tprod k (fun i => x (g i)))) =
      Shift.post T (words (d ∘ f) (r ∘ f) (fun i => x (f i)))
        (words (d ∘ g) (r ∘ g) (fun i => x (g i))) := by
  obtain ⟨u,hu,eu⟩ := singleton_taylor T (d ∘ f) (r ∘ f) (fun i => hr (f i))
    (fun i => x (f i)) h ha
  obtain ⟨v,hv,ev⟩ := singleton_taylor T (d ∘ g) (r ∘ g) (fun i => hr (g i))
    (fun i => x (g i)) h hb
  rw [pairRead_at _ _ u v hu hv,eu,ev,Shift.post,Homogeneous.words,Homogeneous.words,D_fn,D_fn]

include h in
theorem component_post (a : Fin (n+1)) (τ : Cuts a.val (n-a.val)) :
    pairRead
      (component T (d ∘ leftAt a τ) (r ∘ leftAt a τ) (fun i => hr (leftAt a τ i)) 1
          (PiTensorProduct.tprod k (fun i => x (leftAt a τ i))) ⊗ₜ[k]
       component T (d ∘ rightAt a τ) (r ∘ rightAt a τ) (fun i => hr (rightAt a τ i)) 1
          (PiTensorProduct.tprod k (fun i => x (rightAt a τ i)))) =
      Shift.post T (words (d ∘ leftAt a τ) (r ∘ leftAt a τ) (fun i => x (leftAt a τ i)))
        (words (d ∘ rightAt a τ) (r ∘ rightAt a τ) (fun i => x (rightAt a τ i))) := by
  have z₀ : Shift.eval T ([] : Word k I) = 0 := T.zero
  by_cases ha : 0 < a.val
  · by_cases hb : 0 < n-a.val
    · exact two_components T h d r hr x (leftAt a τ) (rightAt a τ) ha hb
    · have hz : n-a.val = 0 := Nat.eq_zero_of_not_pos hb
      have z : words (d ∘ rightAt a τ) (r ∘ rightAt a τ) (fun i => x (rightAt a τ i)) = [] :=
        List.eq_nil_of_length_eq_zero (by simpa only [Homogeneous.words,List.length_ofFn] using hz)
      rw [empty T (d ∘ rightAt a τ) (r ∘ rightAt a τ) (fun i => hr (rightAt a τ i)) (by omega),
        LinearMap.zero_apply,TensorProduct.tmul_zero,map_zero,z,Shift.post,z₀]
      unfold br
      rw [← bracketL_eval,map_zero,smul_zero]
  · have hz : a.val = 0 := Nat.eq_zero_of_not_pos ha
    have z : words (d ∘ leftAt a τ) (r ∘ leftAt a τ) (fun i => x (leftAt a τ i)) = [] :=
        List.eq_nil_of_length_eq_zero (by simpa only [Homogeneous.words,List.length_ofFn] using hz)
    rw [empty T (d ∘ leftAt a τ) (r ∘ leftAt a τ) (fun i => hr (leftAt a τ i)) (by omega),
      LinearMap.zero_apply,TensorProduct.zero_tmul,map_zero,z,Shift.post,z₀]
    unfold br
    rw [← bracketL_eval,map_zero,LinearMap.zero_apply,smul_zero]

include h in
theorem half_split :
    (2:k)⁻¹ • pairRead (OrderedSplit.out P W 1 1
      (Mixed.assemble T r hr 2 (Mixed.pureInput r d x))) =
    (2:k)⁻¹ • ∑ a : Fin (n+1), ∑ τ : Cuts a.val (n-a.val),
      shuffleSign k d a τ •
        Shift.post T (words (d ∘ leftAt a τ) (r ∘ leftAt a τ) (fun i => x (leftAt a τ i)))
          (words (d ∘ rightAt a τ) (r ∘ rightAt a τ) (fun i => x (rightAt a τ i))) := by
  have eq := LinearMap.congr_fun (mixed_finite_coproduct T r hr 1 1) (Mixed.pureInput r d x)
  change OrderedSplit.out P W 1 1 (Mixed.assemble T r hr 2 (Mixed.pureInput r d x)) = _ at eq
  rw [eq,mixedCoproduct_at,cutCoproduct_at]
  simp only [map_sum,map_smul,component_post T h d r hr x]

#print axioms pairRead_at
#print axioms two_components
#print axioms component_post
#print axioms half_split
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetPost

