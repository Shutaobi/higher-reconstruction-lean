import HigherReconstruction.CompletedBarUnitLimit

/-!
# The actual two-sided bar differential on ordinary tensors

T_q = N ⊗_k R^⊗q.  On T_(q+1) ⊗ M, the first q+1 faces are
D_q ⊗ 1, and the last one acts on M with sign (−1)^(q+1).
These formulas also apply separately at every finite quotient level.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open scoped TensorProduct
universe u
variable (k R N M : Type u) [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
local notation "T" => Term k R N
abbrev Two (q : ℕ) := T q ⊗[k] M

def collapse (q : ℕ) (m : M) : T (q+1) →ₗ[k] Two k R N M q :=
  ((LinearMap.toSpanSingleton R M m).restrictScalars k).lTensor (T q)

omit [Module R N] [IsScalarTower k R N] in
theorem collapse_tmul (q : ℕ) (m : M) (x : T q) (r : R) :
    collapse k R N M q m (x ⊗ₜ[k] r) = x ⊗ₜ[k] (r • m) := rfl

def endFace (q : ℕ) : Two k R N M (q+1) →ₗ[k] Two k R N M q :=
  ((Algebra.lsmul k k M : R →ₐ[k] Module.End k M).toLinearMap
    |> TensorProduct.lift |> LinearMap.lTensor (T q)).comp (TensorProduct.assoc k (T q) R M).toLinearMap

def diff (q : ℕ) : Two k R N M (q+1) →ₗ[k] Two k R N M q :=
  (D k R N q).rTensor M + sign k (q+1) • endFace k R N M q

theorem diff_tmul (q : ℕ) (x : T q) (r : R) (m : M) :
    diff k R N M q (x ⊗ₜ[k] r ⊗ₜ[k] m) =
      (D k R N q (x ⊗ₜ[k] r) ⊗ₜ[k] m) +
      sign k (q+1) • (x ⊗ₜ[k] (r • m)) := rfl

theorem diff_collapse (q : ℕ) (m : M) (z : T (q+2)) :
    diff k R N M q (collapse k R N M (q+1) m z) =
      collapse k R N M q m (D k R N (q+1) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul x s =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul,map_zero]
    | add _ _ hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
    | tmul a r =>
      rw [collapse_tmul,diff_tmul,D_succ,map_add,map_smul,rightAct_succ,collapse_tmul,
        collapse_tmul,mul_smul]

theorem diff_sq (q : ℕ) (z : Two k R N M (q+2)) :
    diff k R N M q (diff k R N M (q+1) z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy,zero_add]
  | tmul a m =>
    have he : a ⊗ₜ[k] m = collapse k R N M (q+2) m (a ⊗ₜ[k] (1:R)) := by
      rw [collapse_tmul,one_smul]
    rw [he,diff_collapse,diff_collapse,D_sq,map_zero]

section Natural
variable {k R N M} {R' N' M' : Type u} [CommRing R'] [Algebra k R']
  [AddCommGroup N'] [Module k N'] [Module R' N'] [IsScalarTower k R' N']
  [AddCommGroup M'] [Module k M'] [Module R' M'] [IsScalarTower k R' M']
variable (f : Arrow k R R' N N') (g : Arrow k R R' M M')
def reduceTwo (q : ℕ) : Two k R N M q →ₗ[k] Two k R' N' M' q :=
  TensorProduct.map (mapTerm f q) g.mod

theorem diff_natural (h : f.alg = g.alg) (q : ℕ) (z : Two k R N M (q+1)) :
    reduceTwo f g q (diff k R N M q z) =
      diff k R' N' M' q (reduceTwo f g (q+1) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul x m =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul,map_zero]
    | add _ _ hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
    | tmul a r =>
      rw [diff_tmul,map_add,map_smul]
      simp only [reduceTwo,TensorProduct.map_tmul,mapTerm_tmul,diff_tmul,
        D_natural f,mapTerm_tmul,g.action,h]

end Natural
#print axioms diff_tmul
#print axioms diff_collapse
#print axioms diff_sq
#print axioms diff_natural
end HigherReconstruction.PCTensor.Faces

