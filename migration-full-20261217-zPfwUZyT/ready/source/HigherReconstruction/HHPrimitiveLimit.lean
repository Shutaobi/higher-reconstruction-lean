import HigherReconstruction.HHPrimitiveStabilize

/-!
# §4: the full bar identity and strict inverse from the same tower

Finite support is used on the output side: every specific word is seen
by some stage.  This proves joint faithfulness by coefficient extraction
and needs no abstract continuity or limit-realization premise.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


theorem coeff_stage {g : A → ℤ} {w : List A} (hw : Retained g q w) :
    (coeff (k := k) w).comp (stage g q) = coeff w := by
  classical
  apply ext_word
  intro z
  rw [LinearMap.comp_apply]
  by_cases h : Retained g q z
  · rw [stage_word_keep _ _ _ h]
  · have ne : w ≠ z := fun e => h (e ▸ hw)
    rw [stage_word_drop _ _ _ h,map_zero,coeff_word,if_neg ne]

theorem stage_faithful {C : Type u} (g : A → ℤ) (neg : ∀ x, g x ≤ -1)
    (d : ℕ → ℤ) (cofinal : ∀ r, ∃ i, d i+1 ≤ r)
    {F G : Words k C →ₗ[k] Words k A}
    (same : ∀ i, (stage g (d i+1)).comp F = (stage g (d i+1)).comp G) :
    F = G := by
  apply LinearMap.ext
  intro x
  apply Finsupp.ext
  intro z
  let w := FreeMonoid.toList z
  obtain ⟨i,hi⟩ := cofinal (degree g w)
  have hw : Retained g (d i+1) w := by
    intro a ha
    have e := degree_mem_bound g neg ha
    have le := List.length_pos_of_mem ha
    omega
  have t := congrArg (fun j : Words k C →ₗ[k] Words k A => (coeff w).comp j) (same i)
  change (coeff w).comp ((stage g (d i+1)).comp F) =
    (coeff w).comp ((stage g (d i+1)).comp G) at t
  rw [← LinearMap.comp_assoc,← LinearMap.comp_assoc,coeff_stage hw] at t
  exact LinearMap.congr_fun t x

namespace Tape
variable {d : ℕ → ℤ} (T : Tape M N d)
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)

include T in
theorem cofinal (r : ℤ) : ∃ i, d i+1 ≤ r :=
  ⟨(d 0+1-r).toNat,by rw [T.depth]; omega⟩

theorem chain_at (i : ℕ) (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) :
    (stage N.g (d i+1)).comp (N.b.comp (expand T.limit)) =
      (stage N.g (d i+1)).comp ((expand T.limit).comp M.b) := by
  have bm : barOnStage M.g (d i+1) M.m = (stage M.g (d i+1)).comp M.b :=
    (stage_insertion _ _ _ M.nonpos m M.grade).symm
  have bn : (stage N.g (d i+1)).comp N.b =
      (barOnStage N.g (d i+1) N.m).comp (stage N.g (d i+1)) :=
    stage_bar _ _ _ N.nonpos n N.grade
  rw [← LinearMap.comp_assoc,bn,LinearMap.comp_assoc,T.project,
    (T.l i).bar,bm,← LinearMap.comp_assoc,lower_factor M.nonpos (T.l i).gr,
    ← LinearMap.comp_assoc _ (expand T.limit) _,T.project]

def full : Transition M N where
  f := T.limit
  grade := T.grade
  strict := T.strict
  id0 := T.id0
  amap := stage_faithful _ N.nonpos d T.cofinal fun i => T.chain_at i m n

theorem compose (U : Tape N M d) (inv : ∀ i, (T.l i).Retracts (U.l i)) :
    (expand U.limit).comp (expand T.limit) = LinearMap.id := by
  apply stage_faithful _ M.nonpos d T.cofinal
  intro i
  rw [← LinearMap.comp_assoc,U.project,LinearMap.comp_id]
  have e := lower_factor N.nonpos (U.l i).gr (d i)
  rw [← e,LinearMap.comp_assoc,T.project]
  exact inv i

end Tape

/-- Actual extension of *this* padded lower pair, including the reverse
truncation. Neither map nor inverse is required to equal a given choice
of coefficients below the retained threshold. -/
def ExtendsPair (x : Frame M N q) : Prop :=
  ∃ (u : Transition M N) (v : Transition N M), u.f [] = 0 ∧ v.f [] = 0 ∧
    (expand v.f).comp (expand u.f) = LinearMap.id ∧
    (expand u.f).comp (expand v.f) = LinearMap.id ∧
    (stage N.g (q+1)).comp (expand u.f) = zeroLift N.g q x.f.f ∧
    (stage M.g (q+1)).comp (expand v.f) = zeroLift M.g q x.g.f

namespace Tower
variable (T : Tower M N q)

def forward : Tape M N (fun i => (T.L i).depth) :=
  ⟨fun i => (T.L i).pair.f,fun i => (T.L i).pair.e,fun i => (T.succ i).1,T.lower⟩
def backward : Tape N M (fun i => (T.L i).depth) :=
  ⟨fun i => (T.L i).pair.g,fun i => (T.L i).pair.e',fun i => (T.succ i).2,T.lower⟩

theorem realize (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) :
    ExtendsPair (T.L 0).pair := by
  exact ⟨T.forward.full m n,T.backward.full n m,T.forward.empty,T.backward.empty,
    T.forward.compose T.backward (fun i => (T.L i).pair.inv),
    T.backward.compose T.forward (fun i => (T.L i).pair.inv'),
    T.forward.project 0,T.backward.project 0⟩

end Tower

theorem extend (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
    (deep : q ≤ -2) (advance : HasLifts M N q deep) (x : Frame M N q) :
    ExtendsPair x := by
  obtain ⟨T,e⟩ := Tower.build m n deep advance x
  have full := T.realize m n
  rw [e] at full
  exact full

#print axioms stage_faithful
#print axioms Tape.full
#print axioms Tape.compose
#print axioms extend
end HigherReconstruction.HHPrimitive

