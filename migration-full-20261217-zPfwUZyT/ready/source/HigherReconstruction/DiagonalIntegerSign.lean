import HigherReconstruction.DiagonalEndLimit

/-!
# Agreement of the actual parity involution with integer degree

This verifies on the full homogeneous-operator submodules that the old
operator differential really is the usual degree-n graded commutator.
-/

namespace HigherReconstruction.DiagonalWeights
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators ExteriorCoordinates ExteriorFiniteBasis

def twist {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) := if n%2 = 0 then x else -x

theorem twist_succ {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    twist (n+1) x = -twist n x := by
  unfold twist
  split <;> split <;> first | omega | rw [neg_neg] | rfl

theorem twist_map {M N : Type*} [AddCommGroup M] [AddCommGroup N] {F : Type*}
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (n : ℤ) (x : M) :
    f (twist n x) = twist n (f x) := by
  unfold twist
  split <;> simp

theorem twist_coordinate {A B M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (b : Module.Basis B A M) (i : B) (n : ℤ) (x : M) :
    b.repr (twist n x) i = twist n (b.repr x i) := by
  unfold twist
  split <;> simp

theorem twist_inl {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    (twist n x, (0 : M)) = twist n (x, (0 : M)) := by
  unfold twist
  split <;> simp

theorem twist_inr {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    ((0 : M), -twist n x) = twist (n+1) ((0 : M), x) := by
  rw [twist_succ]
  unfold twist
  split <;> simp

set_option maxHeartbeats 420000 in
theorem grading_fin_basis (A : Type*) [CommRing A] (n : ℕ) (j : Idx n) :
    grading (exteriorFinBasis A n j) = twist (weight n j) (exteriorFinBasis A n j) := by
  induction n with
  | zero =>
    have hg (x : Ext A (Fin 0 → A)) : grading x = x := by
      conv_lhs => rw [exterior_eq_smul_one A _ x, map_smul]
      change _ • KoszulWick.sign 1 = _
      rw [map_one, ← exterior_eq_smul_one]
    rw [hg]
    rfl
  | succ n ih =>
    let b := exteriorFinBasis A n
    let g := exteriorCongr (finSplit A n)
    let e := (g.toLinearEquiv.trans ExteriorSplit.equiv).symm
    have he (x y : Ext A (Fin n → A)) : g (e (x,y)) = ExteriorSplit.assemble (x,y) :=
      g.apply_symm_apply _
    change grading (((b.prod b).map e) j) = twist _ (((b.prod b).map e) j)
    rw [Module.Basis.map_apply, Module.Basis.prod_apply]
    apply g.injective
    have hg (z) : g (grading z) = grading (g z) :=
      (grading_map (finSplit A n).toLinearMap _).symm
    rw [hg, twist_map]
    change Idx n ⊕ Idx n at j
    cases j with
    | inl i =>
      change grading (g (e (b i,0))) = twist (weight n i) (g (e (b i,0)))
      rw [he, grading_assemble, map_zero, neg_zero, show grading (b i) = twist (weight n i) (b i) from ih i]
      rw [twist_inl, twist_map]
    | inr i =>
      change grading (g (e (0,b i))) = twist (weight n i + 1) (g (e (0,b i)))
      rw [he, grading_assemble, map_zero, show grading (b i) = twist (weight n i) (b i) from ih i]
      rw [twist_inr, twist_map]

theorem grading_pi_basis (A I : Type*) [CommRing A] [Fintype I]
    (j : Idx (Fintype.card I)) :
    grading (exteriorPiBasis A I j) = twist (weight (Fintype.card I) j) (exteriorPiBasis A I j) := by
  let e := piCongr A (Fintype.equivFin I).symm
  rw [exteriorPiBasis, Module.Basis.map_apply]
  change grading (exteriorCongr e _) = twist _ (exteriorCongr e _)
  rw [← twist_map, ← grading_fin_basis]
  exact grading_map _ _

theorem grading_coord {A B M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (b : Module.Basis B A M) (w : B → ℤ) (g : Module.End A M)
    (hg : ∀ j, g (b j) = twist (w j) (b j)) (i : B) (x : M) :
    b.repr (g x) i = twist (w i) (b.repr x i) := by
  classical
  let f : M →ₗ[A] A := if (w i)%2 = 0 then b.coord i else -(b.coord i)
  have h : (b.coord i).comp g = f := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, Module.Basis.coord_apply, hg, twist_coordinate]
    by_cases hji : j = i
    · subst j
      by_cases e : w i % 2 = 0 <;> simp [f, twist, e]
    · by_cases e : w i % 2 = 0 <;> simp [f, twist, e, hji]
  change ((b.coord i).comp g) x = _
  rw [h]
  by_cases e : w i % 2 = 0 <;> simp [f, twist, e, Module.Basis.coord_apply]

theorem twist_mono {A : Type*} [CommRing A] {x : Periodic A}
    (n a b : ℤ) (hx : Mono (n+a-b) x) : twist a (twist b x) = twist n x := by
  by_cases hz : 2 * ((n+a-b)/2) = n+a-b
  · unfold twist
    split <;> split <;> split <;> first | omega | rw [neg_neg] | rfl
  · rw [hx.odd_zero hz]
    simp [twist]

theorem parity_twist {A I : Type*} [CommRing A] [Fintype I]
    (n : ℤ) (f : Ops (Periodic A) (I → Periodic A))
    (hf : degree (exteriorPiBasis (Periodic A) I) (weight (Fintype.card I)) n f) :
    parity f = twist n f := by
  let b := exteriorPiBasis (Periodic A) I
  let w := weight (Fintype.card I)
  have he (i) : grading (b i) = twist (w i) (b i) := grading_pi_basis _ _ _
  apply b.ext
  intro j
  apply b.repr.injective
  ext i : 1
  change b.repr (grading (f (grading (b j)))) i = b.repr ((twist n f) (b j)) i
  rw [grading_coord b w grading he, he, twist_map, twist_coordinate, twist_mono n (w i) (w j) (hf i j)]
  change twist n (b.repr (f (b j)) i) = _
  unfold twist
  split
  · rfl
  · rw [LinearMap.neg_apply, map_neg, Finsupp.neg_apply]

#print axioms grading_pi_basis
#print axioms parity_twist
end
end HigherReconstruction.DiagonalWeights

