import HigherReconstruction.HHBarBareVariation

/-! # §4: solve the next coefficient while retaining all lower arities -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.Back
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHBarMap
open DGSide DGSide.Lift
open scoped TensorProduct
universe u
variable {k I J R S Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] {N : Model k I R} {D : Model k J S}
  {X Y Z : AlgebraDG k}


variable {A₀ : Words k I →ₗ[k] X.T} {V : Words k J →ₗ[k] X.T}
  (m : N.d₁ = 0) (ta : Taylor N X.W X.d A₀) (model : Presentation X D V)
  (a : Trial X N D)


namespace Trial

variable {n : ℕ}

include m ta model in
theorem correction (v : Fil n (a.gap A₀ V)) (w : List I) :
    ∃ (x : Letters k J) (y : X.T),
      (∀ j ∈ x.support, D.g j = degree N.g w) ∧
      y ∈ X.W (degree N.g w) ∧
      (N.u ∈ w → x = 0 ∧ y = 0) ∧
      (w.length ≠ n → x = 0 ∧ y = 0) ∧
      (w.length ≤ n → V (letter x) + X.d y = a.gap A₀ V (word w)) := by
  by_cases eq : w.length = n
  · by_cases hu : N.u ∈ w
    · refine ⟨0,0,by simp,Submodule.zero_mem _,by simp,by simp,?_⟩
      intro _
      rw [map_zero,map_zero,map_zero,zero_add,gap_norm ta model a w hu]
    obtain ⟨x,y,gx,gy,e⟩ := split_cycle model (gap_grade ta model a w)
      (closed m ta model a w (v.mono (le_of_eq eq)))
    exact ⟨x,y,gx,gy,fun h => (hu h).elim,fun h => (h eq).elim,fun _ => e⟩
  refine ⟨0,0,by simp,Submodule.zero_mem _,by simp,by simp,?_⟩
  intro le
  rw [map_zero,map_zero,map_zero,zero_add,v w (by omega)]

include m ta model in
theorem improve (pos : 0 < n) (v : Fil n (a.gap A₀ V)) :
    ∃ b : Trial X N D, Fil (n+1) (b.gap A₀ V) ∧
      (∀ w : List I, w.length < n → b.f w = a.f w) ∧ Fil n (b.H - a.H) := by
  choose x y gx gy norm rest solve using correction m ta model a v
  let b : Trial X N D := {
    f := fun w => a.f w - x w
    H := a.H + Lift.extend k y
    z := by rw [a.z,(rest [] (by simp;omega)).1,sub_zero]
    g := by
      intro w hw j hj
      by_contra ne
      have hz : a.f w j = 0 := not_ne_iff.mp fun e => ne (a.g w hw j (Finsupp.mem_support_iff.mpr e))
      have hx : x w j = 0 := not_ne_iff.mp fun e => ne (gx w j (Finsupp.mem_support_iff.mpr e))
      exact (Finsupp.mem_support_iff.mp hj) (by rw [Finsupp.sub_apply,hz,hx,sub_zero])
    u := {
      unit := by rw [a.u.unit,(norm _ List.mem_cons_self).1,sub_zero]
      higher := by
        intro w hw len
        change a.f w - x w = 0
        rw [a.u.higher w hw len,(norm w hw).1,sub_zero] }
    zh := by rw [LinearMap.add_apply,extend_word,a.zh,(rest [] (by simp;omega)).2,add_zero]
    gh := by
      intro w
      rw [LinearMap.add_apply,extend_word]
      apply Submodule.add_mem _ (a.gh w)
      rw [add_zero]; exact gy w
    kh := by
      intro w hw
      rw [LinearMap.add_apply,extend_word,(norm w hw).2,a.kh w hw,add_zero] }
  have eq (w : List I) (hw : w.length < n) : b.f w = a.f w := by
    change a.f w - x w = _
    rw [(rest w hw.ne).1,sub_zero]
  have eh : Fil n (b.H - a.H) := by
    intro w hw
    change (a.H + Lift.extend k y - a.H) (word w) = 0
    rw [add_sub_cancel_left,extend_word,(rest w hw.ne).2]
  refine ⟨b,?_,eq,eh⟩
  intro w hw
  by_cases ne : w = []
  · rw [ne,gap_nil ta model b]
  have le : w.length ≤ n := by omega
  rw [gap_change m ta model a b w ne (fun z hz => eq _ (lt_of_lt_of_le hz le)) (eh.mono le)]
  change _ + V (letter (a.f w - x w - a.f w)) -
    X.d ((a.H + Lift.extend k y) (word w) - a.H (word w)) = 0
  rw [LinearMap.add_apply,extend_word,add_sub_cancel_left,sub_right_comm,sub_self,zero_sub,
    map_neg,map_neg,← solve w le]
  abel

#print axioms split_cycle
#print axioms correction
#print axioms improve
end Trial
end HigherReconstruction.HHPrimitive.COS.Back

