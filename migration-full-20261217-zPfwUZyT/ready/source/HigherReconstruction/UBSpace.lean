import HigherReconstruction.OGChain

/-!
# Discrete tests for a possibly unbounded pseudocompact algebra

Unlike the complexes to which we adjoin h, intermediates are allowed
arbitrary positive degrees. The grading label is again the original
cohomological degree: d on tests lowers it by one. Here the parity
is defined for all integers.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Unbounded

open scoped DirectSum

structure Space (k V : Type u) [Field k] [AddCommGroup V] [Module k V] where
  C : ℤ → Submodule k V
  proj : ℤ → Module.End k V
  image : ∀ n x, proj n x ∈ C n
  onPiece : ∀ {m x}, x ∈ C m → ∀ n, proj n x = if m=n then x else 0
  cover : (⨆ n, C n) = ⊤
  d : Module.End k V
  sq : ∀ x, d (d x) = 0
  shift : ∀ {n x}, x ∈ C n → d x ∈ C (n-1)

namespace Space
variable (A : Space k V)

theorem generate (P : V → Prop) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hi : ∀ n, ∀ x ∈ A.C n, P x) (v : V) : P v :=
  Submodule.iSup_induction A.C (motive:=P) (by rw [A.cover]; exact Submodule.mem_top) hi hz ha

theorem proj_same {i : ℤ} {v : V} (hv : v ∈ A.C i) : A.proj i v = v :=
  (A.onPiece hv _).trans (if_pos rfl)

theorem proj_ne {i j : ℤ} {v : V} (hv : v ∈ A.C i) (h : i ≠ j) : A.proj j v = 0 :=
  (A.onPiece hv _).trans (if_neg h)

theorem proj_d (n : ℤ) (x : V) : A.proj n (A.d x) = A.d (A.proj (n+1) x) := by
  refine A.generate (fun v => A.proj n (A.d v) = A.d (A.proj (n+1) v))
    (by simp only [map_zero]) (fun _ _ ha hb => by simp only [map_add,ha,hb]) ?_ x
  intro m v hv
  by_cases he : m = n+1
  · rw [A.proj_same (show v ∈ A.C (n+1) from he ▸ hv)]
    exact A.proj_same (by simpa [he] using A.shift hv)
  · rw [A.proj_ne (A.shift hv) (show m-1 ≠ n by omega),A.proj_ne hv he,map_zero]

theorem indep : iSupIndep A.C := by
  rw [iSupIndep_def]
  intro n
  apply Submodule.disjoint_def.mpr
  intro z hn hz
  have hk : (⨆ j, ⨆ (_ : j ≠ n), A.C j) ≤ LinearMap.ker (A.proj n) := by
    apply iSup_le; intro j
    apply iSup_le; intro hj x hx
    exact A.proj_ne hx hj
  exact (A.proj_same hn).symm.trans (hk hz)

theorem internal : DirectSum.IsInternal A.C :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top A.indep A.cover

def split : V ≃ₗ[k] ⨁ n, ↥(A.C n) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap A.C) A.internal).symm

def assemble (l : ∀ n, A.C n →ₗ[k] W) : V →ₗ[k] W :=
  (DirectSum.toModule k ℤ W l).comp A.split.toLinearMap

theorem assemble_piece (l : ∀ n, A.C n →ₗ[k] W) (n : ℤ) (x : A.C n) :
    A.assemble l x.val = l n x := by
  have he : A.split x.val = DirectSum.lof k ℤ (fun j => ↥(A.C j)) n x := by
    apply A.split.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (DirectSum.coeLinearMap_of A.C n x).symm
  change DirectSum.toModule k ℤ W l (A.split x.val) = _
  rw [he,DirectSum.toModule_lof]

def parity (k : Type u) [Field k] (n : ℤ) : k := (-1:k)^n.natAbs

def sign : Module.End k V := A.assemble (fun n => parity k n • (A.C n).subtype)

theorem sign_on {n : ℤ} {x : V} (h : x ∈ A.C n) : A.sign x = parity k n • x :=
  A.assemble_piece _ n ⟨x,h⟩

def slice (n : ℤ) : Submodule k (Dual k V) where
  carrier := {f | ∀ j, j ≠ n → ∀ x ∈ A.C j, f x = 0}
  zero_mem' := by intro j _ x _; rfl
  add_mem' := by
    intro f g hf hg j hj x hx
    exact (congrArg₂ (·+·) (hf j hj x hx) (hg j hj x hx)).trans (add_zero _)
  smul_mem' := by
    intro c f hf j hj x hx
    change c • f x = 0
    rw [hf j hj x hx, smul_zero]

def pc : Grading k (Dual k V) where
  C := A.slice
  d := transpose A.d
  sq := by
    intro f; ext x
    change f (A.d (A.d x)) = 0
    rw [A.sq,map_zero]
  shift := by
    intro n f hf j hj x hx
    exact hf (j-1) (by omega) (A.d x) (A.shift hx)

theorem restrict_mem (n : ℤ) (l : Dual k V) : transpose (A.proj n) l ∈ A.pc.C n := by
  intro j hj x hx
  rw [transpose_apply,A.proj_ne hx hj,map_zero]

theorem pc_mem {n : ℤ} {f : Dual k V} :
    f ∈ A.pc.C n ↔ ∀ x, f x = f (A.proj n x) := by
  constructor
  · intro h
    exact A.generate (fun x => f x = f (A.proj n x))
      (by simp only [map_zero]) (fun _ _ a b => by simp only [map_add,← a,← b])
      (fun m v hv => by
        change f v = f (A.proj n v)
        by_cases hn : m = n
        · subst m; rw [A.proj_same hv]
        · rw [A.proj_ne hv hn,map_zero,h m hn v hv])
  · intro h m hm x hx
    exact (h x).trans (by rw [A.proj_ne hx hm,map_zero])

variable (B : Space k W)
def tensorC (n : ℤ) : Submodule k (V ⊗[k] W) :=
  Submodule.span k {z | ∃ (i j : ℤ) (x : V) (y : W), i+j=n ∧ x∈A.C i ∧
    y∈B.C j ∧ z=x⊗ₜ[k]y}

theorem tensor_mem {m n : ℤ} {x : V} {y : W} (hx : x ∈ A.C m) (hy : y ∈ B.C n) :
    x⊗ₜ[k]y ∈ A.tensorC B (m+n) :=
  Submodule.subset_span ⟨m,n,x,y,rfl,hx,hy,rfl⟩

theorem tensor_induction (n : ℤ) (P : ∀ z, z ∈ A.tensorC B n → Prop)
    (pure : ∀ i j (x : V) (y : W), i+j=n → x∈A.C i → y∈B.C j →
      ∀ h, P (x⊗ₜ[k]y) h)
    (zero : P 0 ((A.tensorC B n).zero_mem))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x+y) ((A.tensorC B n).add_mem hx hy))
    (smul : ∀ (r : k) x hx, P x hx → P (r • x) ((A.tensorC B n).smul_mem r hx))
    (z : V ⊗[k] W) (hz : z ∈ A.tensorC B n) : P z hz := by
  refine Submodule.span_induction (p:=P) ?_ zero add smul hz
  rintro _ ⟨i,j,x,y,h,hx,hy,rfl⟩
  exact pure i j _ _ h hx hy _

def tensorD : Module.End k (V ⊗[k] W) :=
  TensorProduct.map A.d LinearMap.id + TensorProduct.map A.sign B.d

theorem tensorD_pure (x : V) (y : W) :
    A.tensorD B (x⊗ₜ[k]y) = A.d x ⊗ₜ[k] y + A.sign x ⊗ₜ[k] B.d y := by
  simp only [tensorD,LinearMap.add_apply,TensorProduct.map_tmul,LinearMap.id_apply]


#print axioms sign_on
#print axioms pc
#print axioms tensorD_pure
end Space
end Unbounded
end HigherReconstruction.PCDual
