import HigherReconstruction.HHBarLiftGauge

/-!
# §4: strict-unit cancellation for gauge residuals

Both twisting cochains may have arbitrary higher components. On a word
containing a unit, only a singleton endpoint can survive the convolution
against a normalized homotopy. This cancels the adjacent insertions.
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


structure Unital (u : I) (L : Words k I →ₗ[k] Q) : Prop where
  nil : L (word []) = 0
  unit : L (word [u]) = 1
  higher : ∀ w, u ∈ w → 2 ≤ w.length → L (word w) = 0

def Kills (u : I) (H : Words k I →ₗ[k] Q) : Prop :=
  ∀ w, u ∈ w → H (word w) = 0

private theorem sum_once {I V : Type*} [AddCommGroup V] (F : I → V) {l : List I} (nd : l.Nodup)
    (i : I) (mem : i ∈ l) (zero : ∀ j ∈ l, j ≠ i → F j = 0) :
    (l.map F).sum = F i := by
  induction l with
  | nil => simp at mem
  | cons j l ih =>
    obtain ⟨hj,nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with h|h
    · subst j
      have z : (l.map F).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
        exact zero x (List.mem_cons_of_mem _ hx) (by intro e; exact hj (e ▸ hx))
      rw [z, add_zero]
    · have ne : j ≠ i := by intro e; exact hj (e.symm ▸ h)
      rw [zero j List.mem_cons_self ne, zero_add, ih nd' h]
      exact fun x hx => zero x (List.mem_cons_of_mem _ hx)

variable {u : I} {L H : Words k I →ₗ[k] Q} (g : I → ℤ)
  (un : Unital u L) (nh : Kills u H)

include un nh in
theorem unit_left (a : I) (w : List I) (hw : u ∈ a::w) :
    conv (LinearMap.mul k Q) L H (word (a::w)) = L (word [a]) * H (word w) := by
  rw [conv_word,sum_once _ (splits_nodup (a::w)) ([a],w) (mem_splits.mpr rfl)]
  · rfl
  rintro ⟨l,r⟩ m ne
  have e := mem_splits.mp m
  rw [LinearMap.mul_apply']
  rw [← e,List.mem_append] at hw
  rcases hw with hl | hr
  · match l with
    | [] => simp at hl
    | [x] =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (show x::r = a::w from e)
      exact (ne rfl).elim
    | x::y::l => rw [un.higher _ hl (by simp),zero_mul]
  · rw [nh r hr,mul_zero]

include un nh in
theorem unit_right (w : List I) (a : I) (hw : u ∈ w++[a]) :
    conv (LinearMap.mul k Q) H L (word (w++[a])) = H (word w) * L (word [a]) := by
  rw [conv_word,sum_once _ (splits_nodup _) (w,[a]) (mem_splits.mpr rfl)]
  · rfl
  rintro ⟨l,r⟩ m ne
  have e := mem_splits.mp m
  rw [LinearMap.mul_apply']
  rw [← e,List.mem_append] at hw
  rcases hw with hl | hr
  · rw [nh l hl,zero_mul]
  · match r with
    | [] => simp at hr
    | [x] =>
      have he := congrArg List.reverse e
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,
        List.cons.injEq] at he
      exact (ne (Prod.ext (List.reverse_injective he.2) (by simp [he.1]))).elim
    | x::y::r => rw [un.higher _ hr (by simp),mul_zero]

include un nh in
theorem left_on_unit (l r : List I) :
    conv (LinearMap.mul k Q) L H (word (l++u::r)) =
      if l.isEmpty then H (word (l++r)) else 0 := by
  cases l with
  | nil => simp only [List.nil_append,unit_left un nh u r List.mem_cons_self,un.unit,one_mul,
      List.isEmpty_nil,if_true]
  | cons a l =>
    rw [List.cons_append,unit_left un nh _ _ (by simp),nh _ (by simp),mul_zero]
    simp

include un nh in
theorem right_on_unit (l r : List I) :
    conv (LinearMap.mul k Q) (H.comp (parity g)) L (word (l++u::r)) =
      if r.isEmpty then koszulSign k (degree g l) • H (word (l++r)) else 0 := by
  have pn : Kills u (H.comp (parity g)) := by
    intro y hy
    rw [LinearMap.comp_apply,parity_word,map_smul,nh y hy,smul_zero]
  cases r using List.reverseRecOn with
  | nil =>
    rw [unit_right un pn _ _ (by simp),un.unit,mul_one,LinearMap.comp_apply,parity_word,map_smul]
    simp
  | append_singleton r a =>
    rw [← List.cons_append,← List.append_assoc,unit_right un pn _ _ (by simp),
      pn _ (by simp),zero_mul]
    simp

theorem same_unit {A₀ B₀ : Words k I →ₗ[k] Q} (a : Unital u A₀) (b : Unital u B₀)
    (w : List I) (hw : u ∈ w) : B₀ (word w) = A₀ (word w) := by
  match w with
  | [] => contradiction
  | [x] =>
    have ex : u = x := by simpa using hw
    rw [← ex,a.unit,b.unit]
  | x::y::w => rw [a.higher _ hw (by simp),b.higher _ hw (by simp)]

theorem residual_kills {A₀ B₀ : Words k I →ₗ[k] Q} (d : Q →ₗ[k] Q)
    (a : Unital N.u A₀) (b : Unital N.u B₀) (v : Kills N.u H) :
    Kills N.u (residual N d A₀ B₀ H) := by
  intro w hw
  simp only [residual,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    same_unit a b w hw,sub_self,v w hw,map_zero]
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hw
  rw [source_unit N v,left_on_unit b v,right_on_unit N.g a v]
  cases l <;> cases r <;> simp [degree,koszulSign]

theorem unital_pull {f : List I → Letters k J} (sf : Strict N.u N'.u f)
    {V : Words k J →ₗ[k] Q} (a : Unital N'.u V) :
    Unital N.u (V.comp (expand f)) where
  nil := by rw [LinearMap.comp_apply,expand_empty,← word_nil,a.nil]
  unit := by rw [LinearMap.comp_apply,expand_singleton,sf.unit,letter_single,one_smul,a.unit]
  higher w hw len := by
    exact linear_kill V (P := fun z => N'.u ∈ z ∧ 2 ≤ z.length)
      (fun v hv => a.higher v hv.1 hv.2)
      (expand_preserves_degenerate f sf.higher sf.unit (supported_word ⟨hw,len⟩))

#print axioms residual_kills
#print axioms unital_pull
end HigherReconstruction.HHBarMap.DGSide.Lift

