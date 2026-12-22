import HigherReconstruction.DiagonalExteriorBlocks

/-!
# Homogeneity of the actual exterior differential over S₀[u,u⁻¹]

The contraction coefficients have u-degree zero; the wedge coefficients
have u-degree two. The result is proved by splitting off one axis and
checking the four matrix blocks, without specializing u or s.
-/

namespace HigherReconstruction.DiagonalWeights
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators ExteriorCoordinates ExteriorFiniteBasis
open ExteriorSplit

section Blocks
variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]

def oldDual (a : Module.Dual S (V × S)) : Module.Dual S V :=
  a.comp (LinearMap.inl S V S)

theorem factorization_assemble (a : Module.Dual S (V × S)) (c : V × S) (x y : Old S V) :
    factorization a c (assemble (x,y)) = assemble
      (factorization (oldDual a) c.1 x + a axis • y,
        c.2 • x - factorization (oldDual a) c.1 y) := by
  have ha : a = (oldDual a).comp (LinearMap.fst S V S) + a axis • axisDual := by
    apply LinearMap.ext
    rintro ⟨v,r⟩
    change a (v,r) = a (v,0) + a axis * r
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
    simp [axis]
  have hc : c = (c.1,0) + c.2 • axis := by simp [axis]
  change contract a (assemble (x,y)) + wedge c (assemble (x,y)) = _
  conv_lhs => rw [ha, hc]
  rw [map_add, map_smul, map_add, map_smul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, assemble_old_contract, assemble_axisDual,
    assemble_old_wedge, assemble_axis]
  rw [← map_smul, ← map_add, ← map_smul, ← map_add, ← map_add]
  apply congrArg assemble
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, factorization,
      LinearMap.add_apply] <;> abel

theorem factorization_congr {W : Type*} [AddCommGroup W] [Module S W] (e : V ≃ₗ[S] W)
    (a : Module.Dual S V) (c : V) (x : Ext S V) :
    factorization (a.comp e.symm.toLinearMap) (e c) (exteriorCongr e x) =
      exteriorCongr e (factorization a c x) := by
  simp only [factorization, LinearMap.add_apply, exteriorCongr_contract, map_add,
    wedge_apply, map_mul, exteriorCongr_creation]
end Blocks

variable {A : Type*} [CommRing A]

def constDual {I : Type*} (a : Module.Dual (Periodic A) (I → Periodic A)) : Prop :=
  ∀ x, (∀ i, Mono 0 (x i)) → Mono 0 (a x)

theorem factorization_fin (n : ℕ) (a : Module.Dual (Periodic A) (Fin n → Periodic A))
    (c : Fin n → Periodic A) (ha : constDual a) (hc : ∀ i, Mono 2 (c i)) :
    degree (exteriorFinBasis (Periodic A) n) (weight n) 1 (factorization a c) := by
  induction n with
  | zero =>
    have az : a = 0 := by
      apply LinearMap.ext
      intro x
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    rw [az, Subsingleton.elim c 0, factorization, map_zero, map_zero, add_zero]
    exact degree.zero _ _ _
  | succ n ih =>
    let e := finSplit (Periodic A) n
    let g := exteriorCongr e
    let iso := (g.toLinearEquiv.trans ExteriorSplit.equiv).symm
    let a' := a.comp e.symm.toLinearMap
    let c' := e c
    have h0 (v : (Fin n → Periodic A) × Periodic A)
        (hx : ∀ i, Mono 0 (v.1 i)) (hy : Mono 0 v.2) : Mono 0 (a' v) := by
      apply ha
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · change Mono 0 (Fin.cons (α := fun _ : Fin (n+1) => Periodic A) v.2 v.1 0)
        rw [Fin.cons_zero]
        exact hy
      · change Mono 0 (Fin.cons (α := fun _ : Fin (n+1) => Periodic A) v.2 v.1 i.succ)
        rw [Fin.cons_succ]
        exact hx i
    have hm : constDual (oldDual a') := fun x hx => h0 (x,0) hx (Mono.zero _)
    have ho := ih (oldDual a') c'.1 hm (fun i => hc i.succ)
    have haxis : Mono (1-1) (a' axis) := h0 axis (fun _ => Mono.zero _) Mono.one
    refine block_degree _ (weight n) 1 _ (factorization a c) iso (a' axis) c'.2 haxis (hc 0) ho ?_
    intro x y
    apply g.injective
    have he (x y : Ext (Periodic A) (Fin n → Periodic A)) : g (iso (x,y)) = assemble (x,y) :=
      g.apply_symm_apply _
    have hd (z) : g (factorization a c z) = factorization a' c' (g z) :=
      (factorization_congr e a c z).symm
    rw [hd, he, he, factorization_assemble]

theorem factorization_pi {I : Type*} [Fintype I]
    (a : Module.Dual (Periodic A) (I → Periodic A))
    (c : I → Periodic A) (ha : constDual a) (hc : ∀ i, Mono 2 (c i)) :
    degree (exteriorPiBasis (Periodic A) I) (weight (Fintype.card I)) 1 (factorization a c) := by
  let e := piCongr (Periodic A) (Fintype.equivFin I).symm
  let a' := a.comp e.toLinearMap
  have ha' : constDual a' := fun x hx => ha (e x) (fun i => hx (Fintype.equivFin I i))
  have hc' : ∀ i, Mono 2 (e.symm c i) := fun i => hc ((Fintype.equivFin I).symm i)
  refine degree.transport (exteriorCongr e).toLinearEquiv (factorization a c) ?_
    (factorization_fin _ a' (e.symm c) ha' hc')
  intro x
  have he : a'.comp e.symm.toLinearMap = a := by
    apply LinearMap.ext
    intro y
    change a (e (e.symm y)) = a y
    rw [LinearEquiv.apply_symm_apply]
  have h := factorization_congr e a' (e.symm c) x
  rw [he, LinearEquiv.apply_symm_apply] at h
  exact h

#print axioms factorization_assemble
#print axioms factorization_pi

end
end HigherReconstruction.DiagonalWeights

