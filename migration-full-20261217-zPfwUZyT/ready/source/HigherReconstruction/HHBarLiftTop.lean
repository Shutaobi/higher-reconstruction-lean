import HigherReconstruction.HHBarLiftLeibniz
import HigherReconstruction.HHBarLiftPrimitive

/-!
# §4: the first open obstruction is a cycle and the bar defect vanishes

In minimal source arity n, the bar differential strictly lowers length.
Each error on the right of the gauge Bianchi equation pairs with a
cochain zero in arity 0. Thus dL on this arity is the negative of the
unary model map applied to a single letter. Injectivity on cohomology
kills that letter and proves closedness. This does not use a lift or
a pre-existing A∞ map between the minimal models.
-/
noncomputable section
namespace HigherReconstruction.HHBarMap.DGSide.Lift
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
variable {k I J R R' A S Q : Type u} [Field k]
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q]
  {M : Model k A S} {P : DGSide M Q} {c : ℤ}
  {N : Model k I R} {N' : Model k J R'}


theorem b_smaller (N : Model k I R) (m : N.d₁ = 0) (w : List I) :
    N.b (word w) ∈ Short k I w.length := by
  rw [Model.b,insertionBar_word]
  apply sum_members
  intro p hp
  obtain ⟨⟨l,t,r⟩,mem,rfl⟩ := List.mem_map.mp hp
  obtain ⟨e,ne⟩ := mem_insertionSites.mp mem
  subst w
  by_cases h : 2 ≤ t.length
  · apply Submodule.smul_mem
    apply short_mono _ (mul_short (l.length + 1) r.length
      (mul_short l.length 1 (word_short l (by omega)) (letter_short (N.m t))) (word_short r (by omega)))
    simp only [List.length_append]
    omega
  match t with
  | [] => contradiction
  | [a] => simp [insertAt,minimal_letters N m]
  | a::b::z => simp at h

theorem conv_top_left {w : List I} {L K : Words k I →ₗ[k] Q}
    (v : Fil w.length L) (z : K (word []) = 0) :
    conv (LinearMap.mul k Q) L K (word w) = 0 := by
  rw [conv_word]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨⟨l,r⟩,m,rfl⟩ := List.mem_map.mp ha
  by_cases e : r = []
  · rw [e,z,map_zero]
  have len := congrArg List.length (mem_splits.mp m)
  rw [List.length_append] at len
  have pos := List.length_pos_iff.mpr e
  rw [v l (by omega),map_zero,LinearMap.zero_apply]

theorem conv_top_right {w : List I} {L K : Words k I →ₗ[k] Q}
    (z : L (word []) = 0) (v : Fil w.length K) :
    conv (LinearMap.mul k Q) L K (word w) = 0 := by
  rw [conv_word]
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨⟨l,r⟩,m,rfl⟩ := List.mem_map.mp ha
  by_cases e : l = []
  · rw [e,z,map_zero,LinearMap.zero_apply]
  have len := congrArg List.length (mem_splits.mp m)
  rw [List.length_append] at len
  have pos := List.length_pos_iff.mpr e
  rw [v r (by omega),map_zero]

theorem fil_parity (g : I → ℤ) {m : ℕ} {L : Words k I →ₗ[k] Q} (f : Fil m L) :
    Fil m (L.comp (parity g)) := by
  intro v hv
  rw [LinearMap.comp_apply,parity_word,map_smul,f v hv,smul_zero]

variable {A₀ B₀ C H : Words k I →ₗ[k] P.Trunc c}

set_option maxHeartbeats 680000 in
theorem bianchi_top (m : N.d₁ = 0)
    (ma : A₀.comp N.b = -((P.truncD c).comp A₀) + quadratic N.g A₀)
    (mb : (P.truncD c).comp B₀ = quadratic N.g B₀ - C - B₀.comp N.b)
    (gb : Pure P c N.g 1 B₀) (gh : Pure P c N.g 0 H)
    (za : A₀ (word []) = 0) (zb : B₀ (word []) = 0) (zh : H (word []) = 0)
    (w : List I)
    (vl : Fil w.length (residual N (P.truncD c) A₀ B₀ H))
    (vc : Fil w.length C) :
    P.truncD c (residual N (P.truncD c) A₀ B₀ H (word w)) = - C (word w) := by
  have sq : (P.truncD c).comp (P.truncD c) = 0 := LinearMap.ext (P.truncD_sq c)
  have a : (P.truncD c).comp A₀ = quadratic N.g A₀ - A₀.comp N.b := by rw [ma]; abel
  have e := LinearMap.congr_fun (gauge_bianchi N _ A₀ B₀ H C sq a mb
    (d_odd_even P c N.g B₀ H gb) (d_even_odd P c N.g A₀ H gh)) (word w)
  have zp : (B₀.comp (parity N.g)) (word []) = 0 := by
    rw [LinearMap.comp_apply,parity_word,map_smul,zb,smul_zero]
  rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,vl.kill (b_smaller N m w),
    LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.add_apply,conv_top_right zp vl,
    conv_top_left (fil_parity N.g vl) za,conv_top_left vc zh,add_zero,add_zero,sub_zero,zero_sub] at e
  exact e

theorem b_empty (N : Model k I R) : N.b (word []) = 0 := by
  rw [Model.b,insertionBar_word]
  simp [insertionSites,splits]

theorem bad_letter {f : List I → Letters k J} (gr : Graded N.g N'.g f)
    (w : List I) (van : Fil w.length (defect (expand f) N.b N'.b)) :
    ∃ x, defect (expand f) N.b N'.b (word w) = letter x := by
  by_cases ne : w = []
  · refine ⟨0,?_⟩
    rw [ne,defect,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      b_empty,map_zero,expand_empty,← word_nil,b_empty,sub_zero,map_zero]
  have rel : Relative (expand f) ((expand f).comp (parity N.g)) (defect (expand f) N.b N'.b) :=
    defect_relative f N.g N'.g gr (insertion_odd _ _) (insertion_odd _ _)
  have z : ((expand f).comp (parity N.g)) 1 = 1 := by
    rw [LinearMap.comp_apply,parity_one,← word_nil,expand_empty]
  exact ⟨_,relative_letter rel (expand_empty f) z ne van⟩

#print axioms b_smaller
#print axioms bianchi_top
#print axioms bad_letter
end HigherReconstruction.HHBarMap.DGSide.Lift

