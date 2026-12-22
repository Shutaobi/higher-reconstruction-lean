import HigherReconstruction.KoszulExteriorCone

/-!
# A coefficient-reducing chain map stays exact under paired exterior cones

The projection may change coefficient rings R → T. It is explicitly
blockwise, sends the added exterior axis to the added target axis,
and preserves surjectivity and acyclicity of the augmentation kernel.
-/

namespace HigherReconstruction.PairedExteriorReduction

open CompletedDiagonalOperators ExteriorSplit ExteriorCoordinates KoszulExteriorCone

noncomputable section

variable {R T A B V W V' W' : Type*} [CommRing R] [CommRing T]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module T B]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module T W]
  [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module T W']

structure Reduction (f : R →+* T) (d : A →ₗ[R] A) (e : B →ₗ[T] B) where
  proj : A →+ B
  scalar : ∀ r x, proj (r • x) = f r • proj x
  chain : ∀ x, proj (d x) = e (proj x)
  onto : Function.Surjective proj
  kernel_exact : ∀ x, d x = 0 → proj x = 0 → ∃ y, d y = x ∧ proj y = 0

def appendProj (q : Ext R V →+ Ext T W) : Ext R (V × R) →+ Ext T (W × T) :=
  assemble.toAddMonoidHom.comp ((q.prodMap q).comp decompose.toAddMonoidHom)

@[simp] theorem appendProj_assemble (q : Ext R V →+ Ext T W) (x y : Ext R V) :
    appendProj q (assemble (x, y)) = assemble (q x, q y) := by
  change assemble ((q.prodMap q) (decompose (assemble (x, y)))) = _
  rw [decompose_assemble]
  rfl

theorem assemble_old_only (x : Ext R V) : assemble (x, 0) = embed x := by
  simp [assemble_apply]

theorem assemble_new_only (x : Ext R V) : assemble (0, x) = eps * embed x := by
  simp [assemble_apply]

theorem appendProj_old (q : Ext R V →+ Ext T W) (x : Ext R V) :
    appendProj q (embed x) = embed (q x) := by
  rw [← assemble_old_only x, appendProj_assemble, map_zero, assemble_old_only]

theorem appendProj_new (q : Ext R V →+ Ext T W) (y : Ext R V) :
    appendProj q (eps * embed y) = eps * embed (q y) := by
  rw [← assemble_new_only y, appendProj_assemble, map_zero, assemble_new_only]


def append {f : R →+* T} {a : Module.Dual R V} {b : Module.Dual T W}
    (q : Reduction f (contract a) (contract b)) (r : R) :
    Reduction f (contract (splitWeight a r)) (contract (splitWeight b (f r))) where
  proj := appendProj q.proj
  scalar t z := by
    obtain ⟨x, y, rfl⟩ := as_blocks z
    rw [← map_smul, Prod.smul_mk, appendProj_assemble, q.scalar, q.scalar,
      ← Prod.smul_mk, map_smul, appendProj_assemble]
  chain z := by
    obtain ⟨x, y, rfl⟩ := as_blocks z
    rw [split_d, appendProj_assemble, appendProj_assemble, split_d, map_add, map_neg,
      q.chain, q.chain, q.scalar]
  onto z := by
    obtain ⟨x, y, rfl⟩ := as_blocks z
    obtain ⟨v, hv⟩ := q.onto x
    obtain ⟨w, hw⟩ := q.onto y
    exact ⟨assemble (v, w), by rw [appendProj_assemble, hv, hw]⟩
  kernel_exact z hz hq := by
    obtain ⟨x, y, rfl⟩ := as_blocks z
    rw [split_d] at hz
    rw [appendProj_assemble] at hq
    obtain ⟨hx, hy⟩ := assemble_eq_zero hz
    obtain ⟨hq₁, hq₂⟩ := assemble_eq_zero hq
    obtain ⟨w, hw, hqw⟩ := q.kernel_exact y (neg_eq_zero.mp hy) hq₂
    obtain ⟨v, hv, hqv⟩ := q.kernel_exact (x + r • w)
      (by rw [map_add, map_smul, hw, hx])
      (by rw [map_add, q.scalar, hq₁, hqw, smul_zero, add_zero])
    refine ⟨assemble (v, -w), ?_, ?_⟩
    · rw [split_d, hv, map_neg, hw, smul_neg, neg_neg, ← sub_eq_add_neg, add_sub_cancel_right]
    · rw [appendProj_assemble, hqv, map_neg, hqw, neg_zero, ← Prod.zero_eq_mk, map_zero]

/-- Transport both differential modules by the actual exterior change
of coordinates. -/
def congr {f : R →+* T} {a : Module.Dual R V} {b : Module.Dual T W}
    (q : Reduction f (contract a) (contract b)) (eV : V ≃ₗ[R] V') (eW : W ≃ₗ[T] W') :
    Reduction f (contract (a.comp eV.symm.toLinearMap)) (contract (b.comp eW.symm.toLinearMap)) where
  proj := (exteriorCongr eW).toAddMonoidHom.comp
    (q.proj.comp (exteriorCongr eV).symm.toAddMonoidHom)
  scalar r x := by
    change exteriorCongr eW (q.proj ((exteriorCongr eV).symm (r • x))) = _
    rw [map_smul, q.scalar, map_smul]
    rfl
  chain x := by
    obtain ⟨y, rfl⟩ := (exteriorCongr eV).surjective x
    change exteriorCongr eW (q.proj ((exteriorCongr eV).symm
      (contract (a.comp eV.symm.toLinearMap) (exteriorCongr eV y)))) =
      contract (b.comp eW.symm.toLinearMap) (exteriorCongr eW (q.proj ((exteriorCongr eV).symm
        (exteriorCongr eV y))))
    rw [exteriorCongr_contract, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
      q.chain, exteriorCongr_contract]
  onto :=
    (exteriorCongr eW).surjective.comp (q.onto.comp (exteriorCongr eV).symm.surjective)
  kernel_exact x hx hqx := by
    obtain ⟨y, rfl⟩ := (exteriorCongr eV).surjective x
    change exteriorCongr eW (q.proj ((exteriorCongr eV).symm (exteriorCongr eV y))) = 0 at hqx
    rw [exteriorCongr_contract, ← (exteriorCongr eV).map_zero] at hx
    rw [AlgEquiv.symm_apply_apply, ← (exteriorCongr eW).map_zero] at hqx
    obtain ⟨z, hz, hqz⟩ := q.kernel_exact y ((exteriorCongr eV).injective hx)
      ((exteriorCongr eW).injective hqx)
    refine ⟨exteriorCongr eV z, ?_, ?_⟩
    · rw [exteriorCongr_contract, hz]
    · change exteriorCongr eW (q.proj ((exteriorCongr eV).symm (exteriorCongr eV z))) = 0
      rw [AlgEquiv.symm_apply_apply, hqz, map_zero]

#print axioms appendProj_assemble
#print axioms append
#print axioms congr

end

end HigherReconstruction.PairedExteriorReduction

