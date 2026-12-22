import HigherReconstruction.PDDegree

/-!
# The degree-n homogeneous completed tensor uses the finite bidegree sum

For each i and j with i+j=n the summand is the dual of the ordinary
tensor of the test pieces. By Rect.compare these are precisely completed
tensor products of the homogeneous weak duals.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

namespace Discrete
variable (A : Discrete k V) (B : Discrete k W)

abbrev Index (n : ℤ) := Fin ((-n).toNat+1)
abbrev RectTest (n : ℤ) (i : Index n) :=
  ↥(A.C (-(i.val:ℤ))) ⊗[k] ↥(B.C (n+i.val))
abbrev Slices (n : ℤ) := ∀ i : Index n, Dual k (A.RectTest B n i)

def emb (n : ℤ) (i : Index n) : A.RectTest B n i →ₗ[k] V ⊗[k] W :=
  TensorProduct.map (A.C (-(i.val:ℤ))).subtype (B.C (n+i.val)).subtype

def part (n : ℤ) (i : Index n) : V ⊗[k] W →ₗ[k] A.RectTest B n i :=
  TensorProduct.map (A.π (-(i.val:ℤ))) (B.π (n+i.val))

theorem proj_emb (n : ℤ) (i : Index n) (x : A.RectTest B n i) :
    (A.tensor B).proj n (A.emb B n i x) = A.emb B n i x := by
  apply (A.tensor B).proj_same
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero];exact ((A.tensor B).C _).zero_mem
  | add x y hx hy => rw [map_add];exact ((A.tensor B).C _).add_mem hx hy
  | tmul x y =>
    rw [emb,TensorProduct.map_tmul]
    have h := A.tensor_mem B x.property y.property
    rw [show -(i.val:ℤ)+(n+i.val)=n by omega] at h
    exact h

theorem part_emb (n : ℤ) (i : Index n) (x : A.RectTest B n i) :
    A.part B n i (A.emb B n i x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [emb,part,TensorProduct.map_tmul,TensorProduct.map_tmul]
    exact congrArg₂ (fun u v => u⊗ₜ[k]v) (Subtype.ext (A.proj_same x.property))
      (Subtype.ext (B.proj_same y.property))

theorem part_ne (n : ℤ) (i j : Index n) (h : j≠i) (x : A.RectTest B n i) :
    A.part B n j (A.emb B n i x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  | tmul x y =>
    have hh : -(i.val:ℤ) ≠ -(j.val:ℤ) := by intro he;apply h;apply Fin.ext;omega
    have hz : A.π (-(j.val:ℤ)) x.val = 0 := Subtype.ext (A.proj_ne x.property hh)
    rw [emb,part,TensorProduct.map_tmul,TensorProduct.map_tmul,Submodule.subtype_apply,
      hz,TensorProduct.zero_tmul]

def components (n : ℤ) : ↥((A.tensor B).pc.C n) →ₗ[k] A.Slices B n :=
  LinearMap.pi (fun i => (transpose (A.emb B n i)).comp ((A.tensor B).pc.C n).subtype)

theorem components_inj (n : ℤ) : Function.Injective (A.components B n) := by
  intro l m h
  apply Subtype.ext;apply LinearMap.ext;intro x
  rw [(A.tensor B).pc_mem.mp l.property x, (A.tensor B).pc_mem.mp m.property x]
  change l.val (A.tensorProj B n x) = m.val (A.tensorProj B n x)
  rw [tensorProj,LinearMap.sum_apply,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  let i : Index n := ⟨a,Finset.mem_range.mp ha⟩
  have he : A.emb B n i (A.part B n i x) =
      TensorProduct.map (A.proj (-(a:ℤ))) (B.proj (n+a)) x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul u v => rw [emb,part,TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul];rfl
  rw [←he]
  exact LinearMap.congr_fun (congrFun h i) _

def combine (n : ℤ) (l : A.Slices B n) : Dual k (V ⊗[k] W) :=
  ∑ i : Index n, transpose (A.part B n i) (l i)

theorem combine_emb (n : ℤ) (l : A.Slices B n) (i : Index n)
    (x : A.RectTest B n i) : A.combine B n l (A.emb B n i x) = l i x := by
  rw [combine,LinearMap.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [transpose_apply,A.part_emb]
  · intro j _ hj;rw [transpose_apply,A.part_ne B n i j hj,map_zero]

theorem components_surj (n : ℤ) : Function.Surjective (A.components B n) := by
  intro l
  refine ⟨⟨_,(A.tensor B).restrict_mem n (A.combine B n l)⟩,?_⟩
  funext i;apply LinearMap.ext;intro x
  change A.combine B n l ((A.tensor B).proj n (A.emb B n i x)) = _
  rw [A.proj_emb,A.combine_emb]

def degree_tensor (n : ℤ) : ↥((A.tensor B).pc.C n) ≃ₗ[k] A.Slices B n :=
  LinearEquiv.ofBijective _ ⟨A.components_inj B n,A.components_surj B n⟩

#print axioms degree_tensor
end Discrete
end HigherReconstruction.PCDual

