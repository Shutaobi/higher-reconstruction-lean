import HigherReconstruction.PeifferChooseParameter

/-! # General linear parameters on one-dimensional support

One may take a k-linear combination of any system of generators of m,
not merely an arbitrary element. The exceptional locus of the construction
is a finite union of proper k-linear subspaces in their k-span.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open IsLocalRing
universe u
variable {k T : Type u} [Field k] [CommRing T] [Algebra k T]

theorem line_finite (v w : T) (P : Ideal T) (avoid : v ∉ P ∨ w ∉ P) :
    {c : k | v + c • w ∈ P}.Finite := by
  apply Set.Subsingleton.finite
  intro c hc d hd
  by_contra ne
  have e : (c-d) • w ∈ P := by
    rw [sub_smul]
    simpa only [add_sub_add_left_eq_sub] using
      P.sub_mem (show v + c • w ∈ P from hc) (show v + d • w ∈ P from hd)
  have hw : w ∈ P := by
    have u := (P.restrictScalars k).smul_mem ((c-d)⁻¹) e
    rwa [inv_smul_smul₀ (sub_ne_zero.mpr ne)] at u
  have hv : v ∈ P := by
    simpa only [add_sub_cancel_right] using P.sub_mem
      (show v + c • w ∈ P from hc) ((P.restrictScalars k).smul_mem c hw)
  exact avoid.elim (fun f => f hv) (fun f => f hw)

variable [Infinite k]

theorem linear_avoid (V : Submodule k T) (S : Set (Ideal T)) (h : S.Finite)
    (proper : ∀ P ∈ S, ∃ w ∈ V, w ∉ P) :
    ∃ v ∈ V, ∀ P ∈ S, v ∉ P := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact ⟨0,V.zero_mem,fun P hp => False.elim hp⟩
  | @insert P S _ h ih =>
    obtain ⟨w,hw,wp⟩ := proper P (Set.mem_insert _ _)
    obtain ⟨v,hv,vp⟩ := ih (fun Q hQ => proper Q (Set.mem_insert_of_mem P hQ))
    have bad : (⋃ Q ∈ insert P S, {c : k | v + c • w ∈ Q}).Finite := by
      refine (h.insert P).biUnion ?_
      intro Q hQ
      apply line_finite
      rcases hQ with rfl|mem
      · exact Or.inr wp
      · exact Or.inl (vp Q mem)
    obtain ⟨c,hc⟩ := bad.exists_notMem
    exact ⟨v+c • w,V.add_mem hv (V.smul_mem c hw),fun Q hQ e =>
      hc (Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr ⟨hQ,e⟩⟩)⟩

variable [IsLocalRing T] [IsNoetherianRing T]
include k in
theorem linear_parameter (I : Ideal T) (dim : DimOne I)
    (s : Set T) (hs : Ideal.span s = maximalIdeal T) :
    ∃ t ∈ Submodule.span k s, t ∈ maximalIdeal T ∧
      ∃ n : ℕ, maximalIdeal T ^ n ≤ I ⊔ Ideal.span {t} := by
  have proper : ∀ P ∈ punctured I, ∃ w ∈ Submodule.span k s, w ∉ P := by
    rintro P ⟨hp,_,ne⟩
    by_contra! all
    apply ne
    apply le_antisymm (le_maximalIdeal_of_isPrime P)
    rw [← hs]
    exact Ideal.span_le.mpr fun w h => all w (Submodule.subset_span h)
  obtain ⟨t,ht,out⟩ := linear_avoid (Submodule.span k s) _ (finite_punctured I dim) proper
  have sub : Submodule.span k s ≤ (maximalIdeal T).restrictScalars k := by
    rw [← hs]
    exact Submodule.span_le.mpr (fun _ hw => Ideal.subset_span hw)
  refine ⟨t,ht,sub ht,contains_max_pow _ ?_⟩
  intro P hp le
  by_contra ne
  exact out P ⟨hp,le_sup_left.trans le,ne⟩
    ((le_sup_right.trans le) (Ideal.subset_span (Set.mem_singleton _)))

variable {A : Type u} [Ring A] [Algebra k A] [Algebra T A] [IsScalarTower k T A] [Module.Finite T A]

theorem linear_fibre (s : Set T) (hs : Ideal.span s = maximalIdeal T)
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (dim : DimOne (supportIdeal T A)) :
    ∃ t ∈ Submodule.span k s, t ∈ maximalIdeal T ∧ Module.Finite k (A ⧸ fibre k A t) := by
  obtain ⟨t,h,h',_,e⟩ := linear_parameter (k:=k) _ dim s hs
  exact ⟨t,h,h',fibre_from_power res e⟩

#print axioms linear_fibre
end HigherReconstruction.ResidueDual.Series

