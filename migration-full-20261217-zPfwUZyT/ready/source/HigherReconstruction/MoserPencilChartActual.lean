import HigherReconstruction.MoserFinitePencil
import HigherReconstruction.MoserPencil

/-! A concrete rectangular matrix pencil: take a basis of the fixed
finite tangent target and lift each basis vector at both endpoints.
A matrix right inverse then produces an actual augmented derivation. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Matrix
open HigherReconstruction.Moser.Pencil
open scoped Matrix

variable {k X : Type*} [Field k] {n : ℕ}

def rightJet (b : JetVec k X n) : JetVec k X n →ₗ[k] JetVec k X n where
  toFun a := jProduct a b
  map_add' a a' := by
    obtain ⟨p,rfl⟩ := polyJet_surj n a
    obtain ⟨q,rfl⟩ := polyJet_surj n a'
    obtain ⟨r,rfl⟩ := polyJet_surj n b
    change jMul (jAdd (polyJet n p) (polyJet n q)) (polyJet n r) = _
    rw [← polyJet_add, ← polyJet_cat]
    simp only [map_add, LinearMap.add_apply]
    rw [polyJet_add, polyJet_cat, polyJet_cat]
    rfl
  map_smul' c a := by
    obtain ⟨p,rfl⟩ := polyJet_surj n a
    obtain ⟨q,rfl⟩ := polyJet_surj n b
    change jMul (jScale c (polyJet n p)) (polyJet n q) = _
    rw [← polyJet_smul, ← polyJet_cat]
    simp only [map_smul, LinearMap.smul_apply]
    rw [polyJet_smul, polyJet_cat]
    rfl

def leftJet (a : JetVec k X n) : JetVec k X n →ₗ[k] JetVec k X n where
  toFun b := jProduct a b
  map_add' b b' := by
    obtain ⟨p,rfl⟩ := polyJet_surj n a
    obtain ⟨q,rfl⟩ := polyJet_surj n b
    obtain ⟨r,rfl⟩ := polyJet_surj n b'
    change jMul (polyJet n p) (jAdd (polyJet n q) (polyJet n r)) = _
    rw [← polyJet_add, ← polyJet_cat, map_add, polyJet_add, polyJet_cat, polyJet_cat]
    rfl
  map_smul' c b := by
    obtain ⟨p,rfl⟩ := polyJet_surj n a
    obtain ⟨q,rfl⟩ := polyJet_surj n b
    change jMul (polyJet n p) (jScale c (polyJet n q)) = _
    rw [← polyJet_smul, ← polyJet_cat, map_smul, polyJet_smul, polyJet_cat]
    rfl

def flattenLinear (k X : Type*) [Field k] (n : ℕ) : JetVec k X n →ₗ[k] Poly k X where
  toFun := flatten
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c P := by
    change (∑ i : Fin n, c • P.val i) = c • (∑ i : Fin n, P.val i)
    exact (Finset.smul_sum ..).symm

def sumDeriv {i : Type*} [Fintype i] (D : i → AugJetDerivation k X n)
    (c : i → k) : AugJetDerivation k X n where
  toLin := ∑ j, c j • (D j).toLin
  leibniz := by
    intro a b
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, AugJetDerivation.leibniz,
      smul_add, Finset.sum_add_distrib]
    change (∑ j, c j • (rightJet b ((D j).toLin a))) +
      (∑ j, c j • (leftJet a ((D j).toLin b))) =
      (rightJet b (∑ j, c j • (D j).toLin a)) +
      (leftJet a (∑ j, c j • (D j).toLin b))
    simp only [map_sum, map_smul]
  letter_aug := by
    intro x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    let L : JetVec k X n →ₗ[k] k :=
      (Finsupp.lapply ([] : List X)).comp (flattenLinear k X n)
    change L (∑ j, c j • (D j).toLin (polyJetLin k X n (word k [x]))) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero (fun j _ => by rw [map_smul]; exact smul_eq_zero_of_right _ ((D j).letter_aug x))

variable [Fintype X] [DecidableEq X]

theorem pencilTangent_sum {i : Type*} [Fintype i]
    (W V : WordSeries k X) (eq : jac wOne W.val = jac wOne V.val) (t : k)
    (D : i → AugJetDerivation k X n) (c : i → k) :
    pencilTangent W V eq t (sumDeriv D c) = ∑ j, c j • pencilTangent W V eq t (D j) := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  change (cyclicProj k X n) ((∑ j, c j • (D j).toLin)
    (polyJetLin k X n (cutPotential n (completedPencil W V t)))) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rfl

open Polynomial

abbrev TangentTarget (W : WordSeries k X) (n : ℕ) :=
  cyclicImageSubmodule n (wideIdeal W)

variable {o i : Type*} [Fintype o] [Fintype i]

def chartMatrix (W V : WordSeries k X) (eq : jac wOne W.val = jac wOne V.val)
    (b : Module.Basis o k (TangentTarget W n)) (D : i → AugJetDerivation k X n) (t : k) :
    Matrix o i k :=
  fun a j => b.equivFun (pencilTangent W V eq t (D j)) a

theorem chartMatrix_evaluate (W V : WordSeries k X) (eq : jac wOne W.val = jac wOne V.val)
    (b : Module.Basis o k (TangentTarget W n)) (D : i → AugJetDerivation k X n)
    (t : k) (c : i → k) :
    chartMatrix W V eq b D t *ᵥ c =
      b.equivFun (pencilTangent W V eq t (sumDeriv D c)) := by
  rw [pencilTangent_sum]
  funext a
  simp only [Matrix.mulVec, dotProduct, chartMatrix, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

omit [Fintype i] in
theorem chartMatrix_affine [DecidableEq o] (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val)
    (b : Module.Basis o k (TangentTarget W n)) (D : i → AugJetDerivation k X n) (t : k) :
    atParam (affine (chartMatrix W V eq b D 0) (chartMatrix W V eq b D 1)) t =
      chartMatrix W V eq b D t := by
  rw [affine_at]
  ext a j
  simp only [chartMatrix, pencilTangent_affine W V eq t, map_smul, map_add,
    Matrix.smul_apply, Matrix.add_apply, Pi.smul_apply, Pi.add_apply]

theorem chartDerivative [DecidableEq o] (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val)
    (b : Module.Basis o k (TangentTarget W n)) (D : i → AugJetDerivation k X n)
    (t : k) {B : Matrix i o k} (v : TangentTarget W n)
    (h : let A := affine (chartMatrix W V eq b D 0) (chartMatrix W V eq b D 1)
         (sectionDet A B).eval t ≠ 0) :
    let A := affine (chartMatrix W V eq b D 0) (chartMatrix W V eq b D 1)
    pencilTangent W V eq t (sumDeriv D (chartSection A B t *ᵥ b.equivFun v)) = v := by
  dsimp only at h ⊢
  apply b.equivFun.injective
  rw [← chartMatrix_evaluate, ← chartMatrix_affine, Matrix.mulVec_mulVec,
    chartSection_right _ _ h, Matrix.one_mulVec]

theorem chartMatrix_finite_lifts [DecidableEq o] (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val)
    (b : Module.Basis o k (TangentTarget W n)) :
    ∃ D : o ⊕ o → AugJetDerivation k X n,
      Function.Surjective (fun c => chartMatrix W V eq b D 0 *ᵥ c) ∧
      Function.Surjective (fun c => chartMatrix W V eq b D 1 *ᵥ c) := by
  classical
  obtain ⟨s0,s1⟩ := pencilTangent_endpoint_surj (n:=n) W V eq
  choose d0 h0 using fun j : o => s0 (b j)
  choose d1 h1 using fun j : o => s1 (b j)
  let D : o ⊕ o → AugJetDerivation k X n := Sum.elim d0 d1
  refine ⟨D,?_,?_⟩
  · intro y
    refine ⟨Sum.elim y (fun _ => 0), ?_⟩
    funext a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, chartMatrix, D, Sum.elim_inl,
      Sum.elim_inr, h0, Module.Basis.equivFun_self, mul_zero, Finset.sum_const_zero, add_zero]
    simp [ite_mul]
  · intro y
    refine ⟨Sum.elim (fun _ => 0) y, ?_⟩
    funext a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, chartMatrix, D, Sum.elim_inl,
      Sum.elim_inr, h1, Module.Basis.equivFun_self, mul_zero, Finset.sum_const_zero, zero_add]
    simp [ite_mul]

#print axioms chartMatrix_finite_lifts
#print axioms chartMatrix_evaluate
#print axioms chartMatrix_affine
#print axioms chartDerivative

end HigherReconstruction.Moser.InverseLimit
