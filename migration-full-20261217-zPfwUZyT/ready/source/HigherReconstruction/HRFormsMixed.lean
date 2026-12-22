import HigherReconstruction.HRFormsTensor

/-!
The finite signed row on tensor inputs in every slot, as an actual
multilinear operation. Verification by extensionality uses only the
interlaced pure-input formula, including for the de Rham identity.
-/
noncomputable section
namespace HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 900000
variable {k : Type} [Field k] {r m n : ℕ}
variable {V W : Fin r → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {B C : Type} [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
variable (p e : Fin r → ℤ) (F : MultilinearMap k V B)

abbrev Mixed (k : Type) [Field k] (V : Fin r → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (e : Fin r → ℤ) (n : ℕ) :=
  InterSlots k V (fun i => ↥(piece k n (e i)))

def signed (n : ℕ) : MultilinearMap k (Mixed k V e n) (B ⊗[k] Forms k n) :=
  (extend n p e (PiTensorProduct.lift F)).compMultilinearMap
    (regroup k V (fun i => ↥(piece k n (e i))))

theorem signed_pure (x : ∀ i, V i) (a : ∀ i, piece k n (e i)) :
    signed p e F n (fun i => x i ⊗ₜ[k] a i) = atom p e (F x) (fun i => (a i).val) := by
  rw [signed,LinearMap.compMultilinearMap_apply,regroup_pure,extend_pure,PiTensorProduct.lift.tprod]


theorem signed_degree (x : ∀ i, Mixed k V e n i) :
    signed p e F n x ∈ LinearMap.range ((piece k n (∑ i, e i)).subtype.lTensor B) := by
  rw [signed,LinearMap.compMultilinearMap_apply]
  generalize regroup k V (fun i => ↥(piece k n (e i))) x = z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | tmul v a =>
    rw [extend,LinearMap.smul_apply,TensorProduct.map_tmul]
    apply Submodule.smul_mem
    exact ⟨PiTensorProduct.lift F v ⊗ₜ[k]
      (⟨product k n e a,product_hom e a⟩ : piece k n (∑ i, e i)),rfl⟩

theorem signed_zero (h : ∀ x, F x = 0) (n : ℕ) : signed p e F n = 0 := by
  apply extSlots
  intro x a
  rw [signed_pure,h,atom,TensorProduct.zero_tmul,smul_zero]
  rfl

theorem signed_post (G : MultilinearMap k W C) (source : ∀ i, V i →ₗ[k] W i)
    (target : B →ₗ[k] C) (h : ∀ x, target (F x) = G (fun i => source i (x i)))
    (x : ∀ i, Mixed k V e n i) :
    target.rTensor (Forms k n) (signed p e F n x) =
      signed p e G n (fun i => (source i).rTensor (piece k n (e i)) (x i)) := by
  suffices eq : (target.rTensor (Forms k n)).compMultilinearMap (signed p e F n) =
      (signed p e G n).compLinearMap (fun i => (source i).rTensor (piece k n (e i)))
      from MultilinearMap.congr_fun eq x
  apply extSlots
  intro y a
  simp only [LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply,
    LinearMap.rTensor_tmul,signed_pure,atom,map_smul,h]

theorem signed_pull (θ : Fin (m+1) → Fin (n+1)) (x : ∀ i, Mixed k V e n i) :
    (pull k θ).toLinearMap.lTensor B (signed p e F n x) =
      signed p e F m (fun i => (pullPiece k θ (e i)).lTensor (V i) (x i)) := by
  suffices eq : ((pull k θ).toLinearMap.lTensor B).compMultilinearMap (signed p e F n) =
      (signed p e F m).compLinearMap (fun i => (pullPiece k θ (e i)).lTensor (V i))
      from MultilinearMap.congr_fun eq x
  apply extSlots
  intro y a
  simp only [LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply,
    LinearMap.lTensor_tmul,signed_pure,atom,map_smul,AlgHom.toLinearMap_apply,
    map_list_prod,List.map_ofFn]
  rfl

#print axioms signed_pure
#print axioms signed_degree
#print axioms signed_zero
#print axioms signed_post
#print axioms signed_pull

def atSlot (k : Type) [Field k] (n : ℕ) (e : Fin r → ℤ) (i j : Fin r) :
    piece k n (e j) →ₗ[k] piece k n (bump e i j) :=
  (((if j=i then d k n else LinearMap.id : Module.End k (Forms k n))).domRestrict
    (piece k n (e j))).codRestrict _ (by
      intro a
      rw [LinearMap.domRestrict_apply]
      by_cases h : j=i
      · rw [if_pos h,bump,if_pos h]
        exact Hom.diff a.property
      · rw [if_neg h,bump,if_neg h,add_zero,LinearMap.id_apply]
        exact a.property)

theorem atSlot_val {k : Type} [Field k] (e : Fin r → ℤ) (i : Fin r)
    (a : ∀ j, piece k n (e j)) :
    (fun j => (atSlot k n e i j (a j)).val) = replaceD (fun j => (a j).val) i := by
  funext j
  by_cases h : j=i <;> simp [atSlot,replaceD,h]

#print axioms atSlot_val

theorem signed_d (x : ∀ i, Mixed k V e n i) :
    vertical k n B (∑ i, p i) (signed p e F n x) =
      ∑ i, Weight.χ k (HRForms.pre (p+e) i + p i) •
        signed p (bump e i) F n (fun j => (atSlot k n e i j).lTensor (V j) (x j)) := by
  suffices eq : (vertical k n B (∑ i, p i)).compMultilinearMap (signed p e F n) =
      ∑ i, Weight.χ k (HRForms.pre (p+e) i + p i) •
        (signed p (bump e i) F n).compLinearMap (fun j => (atSlot k n e i j).lTensor (V j)) by
    simpa only [LinearMap.compMultilinearMap_apply,MultilinearMap.sum_apply,
      MultilinearMap.smul_apply,MultilinearMap.compLinearMap_apply] using
        MultilinearMap.congr_fun eq x
  apply extSlots
  intro y a
  simp only [LinearMap.compMultilinearMap_apply,MultilinearMap.sum_apply,
    MultilinearMap.smul_apply,MultilinearMap.compLinearMap_apply,
    LinearMap.lTensor_tmul,signed_pure,atSlot_val]
  simpa only [add_zero,show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul] using
    atom_d p e 0 (F y) (fun j => (a j).val) (fun j => (a j).property)

#print axioms signed_d
end HigherReconstruction.HRForms
end
