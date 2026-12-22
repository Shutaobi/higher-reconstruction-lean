import HigherReconstruction.HHBarArity
import HigherReconstruction.PeifferTwoTerm

/-!
# Finite detection for actual two-term bar complexes

Derive the all-word square and chain laws from projected identities in
arities ≤4 and ≤3. In particular, the occurrence in arity 4 is not
discarded simply because the operations have arity at most 3.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

def Weight (g : I → ℤ) (m : List I → Letters k I) : Prop :=
  ∀ w, w ≠ [] → ∀ i ∈ (m w).support, g i = degree g w + 1

def Two (g : I → ℤ) : Prop := ∀ i, -2 ≤ g i ∧ g i ≤ -1

variable {g : I → ℤ} {h : J → ℤ}
  {m : List I → Letters k I} {n : List J → Letters k J} {f : List I → Letters k J}

theorem weight_insert (hm : Weight g m) (w : List I) :
    insertionBar g m (word w) ∈ Homogeneous k g (degree g w+1) := by
  rw [insertionBar_word]
  have each : ∀ s ∈ insertionSites w, insertAt g m s ∈ Homogeneous k g (degree g w+1) := by
    intro ⟨l,U,r⟩ hi
    obtain ⟨flat,hn⟩ := mem_insertionSites.mp hi
    have pr := grade_mul (grade_mul (word_grade (k:=k) g l) (letter_grade (hm U hn)))
      (word_grade (k:=k) g r)
    have d : degree g l + (degree g U+1) + degree g r = degree g w+1 := by
      rw [← flat,degree_append,degree_append]
      omega
    rw [d] at pr
    exact (Homogeneous k g _).smul_mem _ pr
  generalize insertionSites w = l at each ⊢
  induction l with
  | nil => simp
  | cons s l ih =>
    exact (Homogeneous k g _).add_mem (each s List.mem_cons_self)
      (ih fun s hs => each s (List.mem_cons_of_mem _ hs))

theorem shifted {j d : ℤ}
    (L : Words k I →ₗ[k] Words k J)
    (basis : ∀ w, L (word w) ∈ Homogeneous k h (degree g w+d))
    {x : Words k I} (hx : x ∈ Homogeneous k g j) :
    L x ∈ Homogeneous k h (j+d) := by
  apply map_mem_of_single L x
  intro i hi
  have he : degree g (FreeMonoid.toList i) = j := (Finsupp.mem_supported k x).mp hx hi
  change L (word (FreeMonoid.toList i)) ∈ _
  rw [← he]
  exact basis _

theorem out_of_range (hh : Two h) {j : ℤ} {x : Words k J}
    (hx : x ∈ Homogeneous k h j) (lo : j < -2) : corestrict x = 0 := by
  apply Finsupp.ext
  intro i
  rw [Finsupp.zero_apply]
  by_contra nz
  rw [corestrict_coeff,coeff_eval] at nz
  have hw := (Finsupp.mem_supported k x).mp hx (Finsupp.mem_support_iff.mpr nz)
  change degree h [i] = j at hw
  have hi := hh i
  simp [degree] at hw
  omega

theorem odd_square (hm : Weight g m) :
    Relative LinearMap.id LinearMap.id
      ((insertionBar g m).comp (insertionBar g m)) := by
  let b := insertionBar g m
  have odd : BarCoderivation.Odd g b := insertion_odd _ _
  have anti : (parity g).comp b = - b.comp (parity g) := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      parity_grade (weight_insert hm w), parity_word, map_smul, koszulSign_add,
      show koszulSign k 1 = -1 by simp [koszulSign], mul_neg_one, neg_smul]
  have flip : TensorProduct.map ((parity g).comp b) b = -TensorProduct.map (b.comp (parity g)) b := by
    rw [anti]
    apply TensorProduct.ext'
    intro x y
    simp only [TensorProduct.map_tmul, LinearMap.neg_apply, TensorProduct.neg_tmul]
  change Relative LinearMap.id LinearMap.id (b.comp b)
  unfold BarCoderivation.Odd Relative at odd
  unfold Relative
  rw [← LinearMap.comp_assoc, odd, LinearMap.comp_assoc, odd]
  simp only [← LinearMap.comp_assoc, LinearMap.comp_add, LinearMap.add_comp,
    ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, parity_sq, flip,
    LinearMap.neg_comp]
  abel

theorem square_of (hg : Two g) (hm : Weight g m)
    (check : ∀ w : List I, w.length ≤ 4 →
      taylor m (insertionBar g m (word w)) = 0) :
    (insertionBar g m).comp (insertionBar g m) = 0 := by
  apply (odd_square hm).detect rfl rfl
  apply ext_word
  intro w
  change corestrict (insertionBar g m (insertionBar g m (word w))) = 0
  by_cases le : w.length ≤ 4
  · rw [← LinearMap.comp_apply, corestrict_insertion]
    exact check w le
  · apply out_of_range hg (shifted _ (weight_insert hm) (weight_insert hm w))
    have hw := degree_le_length g (fun i => (hg i).2) w
    omega

theorem map_of (hg : Two g) (hh : Two h) (hm : Weight g m) (hn : Weight h n)
    (hf : Graded g h f)
    (check : ∀ w : List I, w.length ≤ 3 →
      taylor n (expand f (word w)) = taylor f (insertionBar g m (word w))) :
    (insertionBar h n).comp (expand f) = (expand f).comp (insertionBar g m) := by
  apply (corestrict_defect_iff f g h hf (insertion_odd _ _) (insertion_odd _ _)).mp
  apply ext_word
  intro w
  rw [LinearMap.comp_apply, LinearMap.zero_apply, defect, LinearMap.sub_apply, map_sub,
    sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases le : w.length ≤ 3
  · rw [← LinearMap.comp_apply, corestrict_insertion, ← LinearMap.comp_apply corestrict (expand f),
      corestrict_expand]
    exact check w le
  · have hw := degree_le_length g (fun i => (hg i).2) w
    have lo : degree g w + 1 < -2 := by omega
    have a := shifted _ (weight_insert hn) (expand_word_grade f g h hf w)
    have b := shifted (h := h) (d := 0) (expand f)
      (fun t => by simpa only [add_zero] using expand_word_grade f g h hf t)
      (weight_insert hm w)
    exact (out_of_range hh a lo).trans (out_of_range hh b (by omega)).symm

#print axioms odd_square
#print axioms square_of
#print axioms map_of

end HigherReconstruction.PeifferBar

