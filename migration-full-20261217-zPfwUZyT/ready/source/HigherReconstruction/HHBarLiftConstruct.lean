import HigherReconstruction.HHBarLiftRepair

/-!
# §4: finite arity Kadeishvili comparison into a bounded dg stage

A strict unit-only initial coefficient starts the recursion. The first
correction therefore takes place already at arity one. There is no
limit passage: the residual in arity n has actual degree at most 1−n,
so for n>1−c it vanishes without any further correction. The resulting
gauge equation yields the full bar equation, including the last arity.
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


variable {D : Model k J S} {h : c ≤ 0}
  {A₀ : Words k I →ₗ[k] P.Trunc c} {V : Words k J →ₗ[k] P.Trunc c}
  {U : Letters k J →ₗ[k] P.Trunc c}
  (m : N.d₁ = 0) (ta : Twisting P c N A₀) (model : P.IsTruncationModel h D V U)
  (a : Candidate P c N D)


namespace Candidate

def initial (P : DGSide M Q) (c : ℤ) (N : Model k I R) (D : Model k J S) :
    Candidate P c N D := by
  classical
  refine {
    f := fun w => if w = [N.u] then Finsupp.single D.u 1 else 0
    H := 0
    z := by simp
    g := ?_
    u := ?_
    zh := rfl
    gh := fun _ => Submodule.zero_mem _
    kh := fun _ _ => rfl }
  · intro w _ j hj
    by_cases eq : w = [N.u]
    · subst w
      simp only [if_true] at hj
      have e := ((Finsupp.mem_support_single j D.u (1:k)).mp hj).1
      simp [e,D.unitGrade,N.unitGrade,degree]
    · simp [eq] at hj
  · refine ⟨by simp,?_⟩
    intro w _ len
    have ne : w ≠ [N.u] := by intro q; simp [q] at len
    exact if_neg ne

theorem fil_one {L : Words k I →ₗ[k] Q} (z : L (word []) = 0) : Fil 1 L := by
  intro w hw
  have e : w = [] := List.length_eq_zero_iff.mp (by omega)
  rw [e,z]

include m ta model in
theorem at_arity (n : ℕ) : ∃ b : Candidate P c N D, Fil (n+1) (b.gap A₀ V) := by
  induction n with
  | zero =>
    let b := initial P c N D
    exact ⟨b,fil_one (gap_nil ta model b)⟩
  | succ n ih =>
    obtain ⟨b,e⟩ := ih
    obtain ⟨b',e',_⟩ := improve m ta model b (by omega) e
    exact ⟨b',e'⟩

include ta model in
theorem past_bottom (w : List I) (long : 1 - c < (w.length : ℤ)) :
    a.gap A₀ V (word w) = 0 := by
  have len := degree_le_length N.g N.nonpos w
  have g := gap_grade ta model a w
  rwa [P.trunc_below c (by omega),Submodule.mem_bot] at g

include m ta model in
theorem construct : ∃ b : Candidate P c N D, b.gap A₀ V = 0 := by
  obtain ⟨b,v⟩ := at_arity m ta model (1-c).toNat
  refine ⟨b,?_⟩
  apply ext_word
  intro w
  by_cases lt : w.length < (1-c).toNat+1
  · exact v w lt
  exact past_bottom ta model b w (by omega)

include m ta model in
theorem first (gap_zero : a.gap A₀ V = 0) (i : I) :
    P.truncD c (a.H (word [i])) = U (a.f [i]) - A₀ (word [i]) := by
  have hb : Fil ([i] : List I).length a.H := fil_one a.zh
  have bz := (unital_pull a.u (target_twist model).un).nil
  have l := conv_top_right bz hb
  have r := conv_top_left (fil_parity N.g hb) ta.un.nil
  have e := LinearMap.congr_fun gap_zero (word [i])
  have u : V (letter (a.f [i])) = U (a.f [i]) := model.2.2.2.2.2.2.2.2.1 _
  rw [gap,residual,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.sub_apply,l,r,LinearMap.comp_apply,expand_singleton,u,
    LinearMap.comp_apply,LinearMap.comp_apply,hb.kill (b_smaller N m [i]),add_zero,
    add_zero,sub_zero,LinearMap.zero_apply,sub_eq_zero] at e
  exact e.symm

#print axioms at_arity
#print axioms construct
#print axioms first
end Candidate
end HigherReconstruction.HHBarMap.DGSide.Lift

