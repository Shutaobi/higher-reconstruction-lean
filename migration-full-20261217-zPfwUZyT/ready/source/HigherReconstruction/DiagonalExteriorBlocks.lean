import HigherReconstruction.DiagonalLaurentPieces

/-!
# Signed two-by-two blocks and homogeneous exterior basis weights

The first block consists of the old exterior monomials. The second
consists of ε times those monomials and therefore has weight one higher.
The off-diagonal blocks have scalar degrees n−1 and n+1.
-/

namespace HigherReconstruction.DiagonalWeights
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators ExteriorCoordinates ExteriorFiniteBasis

def weight : (n : ℕ) → Idx n → ℤ
  | 0, _ => 0
  | n+1, i => Sum.elim (weight n) (fun j => weight n j + 1) i

variable {A B M N : Type*} [CommRing A] [AddCommGroup M] [AddCommGroup N]
    [Module (Periodic A) M] [Module (Periodic A) N]

theorem scalar_coord (b : Module.Basis B (Periodic A) M) (w : B → ℤ)
    (i j : B) {u : Periodic A} {n : ℤ} (hu : Mono n u) :
    Mono (n+w i-w j) (b.repr (u • b j) i) := by
  classical
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
  split
  · next h => rw [h, add_sub_cancel_right, mul_one]; exact hu
  · rw [mul_zero]; exact Mono.zero _

theorem block_degree (b : Module.Basis B (Periodic A) M) (w : B → ℤ) (n : ℤ)
    (f : Module.End (Periodic A) M) (g : Module.End (Periodic A) N)
    (e : (M × M) ≃ₗ[Periodic A] N)
    (a c : Periodic A) (ha : Mono (n-1) a) (hc : Mono (n+1) c)
    (hf : degree b w n f)
    (hg : ∀ x y, g (e (x,y)) = e (f x + a • y, c • x - f y)) :
    degree ((b.prod b).map e) (Sum.elim w (fun j => w j + 1)) n g := by
  intro i j
  rw [Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Module.Basis.prod_apply]
  cases j with
  | inl j =>
    change Mono _ ((b.prod b).repr (e.symm (g (e (b j,0)))) i)
    rw [hg, LinearEquiv.symm_apply_apply, smul_zero, add_zero, map_zero, sub_zero]
    cases i with
    | inl i =>
      rw [Module.Basis.prod_repr_inl]
      exact hf i j
    | inr i =>
      rw [Module.Basis.prod_repr_inr]
      change Mono (n + (w i + 1) - w j) (b.repr (c • b j) i)
      rw [show n + (w i + 1) - w j = n + 1 + w i - w j by omega]
      exact scalar_coord b w i j hc
  | inr j =>
    change Mono _ ((b.prod b).repr (e.symm (g (e (0,b j)))) i)
    rw [hg, LinearEquiv.symm_apply_apply, smul_zero, map_zero, zero_add, zero_sub]
    cases i with
    | inl i =>
      rw [Module.Basis.prod_repr_inl]
      change Mono (n + w i - (w j+1)) (b.repr (a • b j) i)
      rw [show n + w i - (w j+1) = n - 1 + w i - w j by omega]
      exact scalar_coord b w i j ha
    | inr i =>
      rw [Module.Basis.prod_repr_inr]
      change Mono (n + (w i + 1) - (w j+1)) (b.repr (-(f (b j))) i)
      rw [show n + (w i + 1) - (w j+1) = n + w i - w j by omega, map_neg, Finsupp.neg_apply]
      exact (hf i j).neg

section Sign
open ExteriorSplit
variable {S V W : Type*} [CommRing S] [AddCommGroup V] [AddCommGroup W]
    [Module S V] [Module S W]

theorem grading_map (e : V →ₗ[S] W) (x : Ext S V) :
    grading (ExteriorAlgebra.map e x) = ExteriorAlgebra.map e (grading x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    change KoszulWick.sign _ = ExteriorAlgebra.map e (KoszulWick.sign _)
    simp only [AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    change KoszulWick.sign (ExteriorAlgebra.map e (ExteriorAlgebra.ι S v * x)) =
      ExteriorAlgebra.map e (KoszulWick.sign (ExteriorAlgebra.ι S v * x))
    change KoszulWick.sign (ExteriorAlgebra.map e x) =
      ExteriorAlgebra.map e (KoszulWick.sign x) at hx
    rw [map_mul, map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.involute_ι, hx,
      map_mul, CliffordAlgebra.involute_ι, map_mul, map_neg, ExteriorAlgebra.map_apply_ι]

theorem grading_assemble (x y : Old S V) :
    grading (assemble (x,y)) = assemble (grading x, -grading y) := by
  have h (z : Old S V) : KoszulWick.sign (embed z) = embed (KoszulWick.sign z) :=
    grading_map (LinearMap.inl S V S) z
  rw [assemble_apply, assemble_apply, eps]
  change KoszulWick.sign _ = embed (KoszulWick.sign x) + _ * embed (-KoszulWick.sign y)
  rw [map_add, map_mul, CliffordAlgebra.involute_ι, h, h, map_neg, neg_mul, mul_neg]

end Sign

theorem grading_fin (A : Type*) [CommRing A] (n : ℕ) :
    degree (exteriorFinBasis (Periodic A) n) (weight n) 0 grading := by
  induction n with
  | zero =>
    have hg (x : Ext (Periodic A) (Fin 0 → Periodic A)) : grading x = x := by
      conv_lhs => rw [exterior_eq_smul_one (Periodic A) _ x, map_smul]
      change _ • KoszulWick.sign 1 = _
      rw [map_one, ← exterior_eq_smul_one]
    intro i j
    rw [hg, Module.Basis.repr_self]
    have h : j = i := Subsingleton.elim (α := PUnit) j i
    rw [h, Finsupp.single_eq_same, add_sub_cancel_right]
    exact Mono.one
  | succ n ih =>
    let e := ((exteriorCongr (finSplit (Periodic A) n)).toLinearEquiv.trans ExteriorSplit.equiv).symm
    refine block_degree _ (weight n) 0 grading grading e 0 0 (Mono.zero _) (Mono.zero _) ih ?_
    intro x y
    rw [zero_smul, zero_smul, add_zero, zero_sub]
    let g := exteriorCongr (finSplit (Periodic A) n)
    apply g.injective
    have he (x y : Ext (Periodic A) (Fin n → Periodic A)) : g (e (x,y)) = ExteriorSplit.assemble (x,y) :=
      g.apply_symm_apply _
    rw [← show grading (g (e (x,y))) = g (grading (e (x,y))) from
        grading_map (finSplit (Periodic A) n).toLinearMap _, he, he, grading_assemble]

theorem grading_pi (A I : Type*) [CommRing A] [Fintype I] :
    degree (exteriorPiBasis (Periodic A) I) (weight (Fintype.card I)) 0 grading :=
  degree.transport (exteriorCongr (piCongr (Periodic A) (Fintype.equivFin I).symm)).toLinearEquiv
    grading (grading_map _) (grading_fin A _)

#print axioms block_degree
#print axioms grading_pi

end
end HigherReconstruction.DiagonalWeights

