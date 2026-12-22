import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel

/-!
# Coefficient derivatives on the absolute diagonal Koszul model

This formalizes the differentiated cycle identity in Lemma 2.2,
including the term arising from d ξ₀ = uF. This model is ordinary
(algebraic) exterior algebra; no continuous HH cochain comparison.
-/

namespace HigherReconstruction.KoszulHessian

open scoped RightActions

noncomputable section

abbrev Forms (R I : Type*) [CommRing R] := ExteriorAlgebra R (I → R)
abbrev Jets (R I : Type*) [CommRing R] := TrivSqZeroExt (Forms R I) (Forms R I)

section Jets

variable {k R I : Type*} [CommRing k] [CommRing R] [Algebra k R]
  (δ : Derivation k R R)

def coords (v : I → R) : I → R := fun i => δ (v i)

def scalarJet : R →+* Jets R I where
  toFun r := (algebraMap R (Forms R I) r, algebraMap R (Forms R I) (δ r))
  map_one' := by apply TrivSqZeroExt.ext <;> simp [Derivation.map_one_eq_zero]
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp
    · change algebraMap R (Forms R I) (δ (x * y)) =
        algebraMap R (Forms R I) x * algebraMap R (Forms R I) (δ y) +
          algebraMap R (Forms R I) (δ x) * algebraMap R (Forms R I) y
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y (δ x), map_add, map_mul, map_mul]

theorem scalarJet_central (r : R) (x : Jets R I) :
    scalarJet δ r * x = x * scalarJet δ r := by
  apply TrivSqZeroExt.ext
  · exact Algebra.commutes r x.fst
  · change algebraMap R _ r * x.snd + algebraMap R _ (δ r) * x.fst =
      x.fst * algebraMap R _ (δ r) + x.snd * algebraMap R _ r
    rw [Algebra.commutes r, Algebra.commutes (δ r), add_comm]

def jetAlgebra : Algebra R (Jets R I) :=
  (scalarJet δ).toAlgebra' (scalarJet_central δ)

def generatorJet :
    letI := jetAlgebra (I := I) δ
    letI : Module R (Jets R I) := Algebra.toModule
    (I → R) →ₗ[R] Jets R I := by
  letI := jetAlgebra (I := I) δ
  letI : Module R (Jets R I) := Algebra.toModule
  refine {
    toFun := fun v ↦ (ExteriorAlgebra.ι R v, ExteriorAlgebra.ι R (coords δ v))
    map_add' := ?_
    map_smul' := ?_
  }
  · intro v w
    apply TrivSqZeroExt.ext
    · exact map_add (ExteriorAlgebra.ι R) v w
    · change ExteriorAlgebra.ι R (coords δ (v + w)) =
        ExteriorAlgebra.ι R (coords δ v) + ExteriorAlgebra.ι R (coords δ w)
      rw [show coords δ (v + w) = coords δ v + coords δ w by
        funext i; exact map_add δ (v i) (w i), map_add]
  · intro r v
    rw [RingHom.id_apply]
    change _ = scalarJet δ r * _
    apply TrivSqZeroExt.ext
    · change (ExteriorAlgebra.ι R) (r • v) = algebraMap R (Forms R I) r * (ExteriorAlgebra.ι R) v
      rw [show (ExteriorAlgebra.ι R) (r • v) = r • (ExteriorAlgebra.ι R) v from
        map_smul _ _ _]
      exact Algebra.smul_def _ _
    · change ExteriorAlgebra.ι R (coords δ (r • v)) =
        algebraMap R (Forms R I) r * ExteriorAlgebra.ι R (coords δ v) +
          algebraMap R (Forms R I) (δ r) * ExteriorAlgebra.ι R v
      have c : coords δ (r • v) = r • coords δ v + δ r • v := by
        funext i
        simpa only [coords, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_comm (v i) (δ r)]
          using δ.leibniz r (v i)
      rw [c, map_add, map_smul, map_smul, Algebra.smul_def r, Algebra.smul_def (δ r)]

theorem generatorJet_sq :
    ∀ v : I → R, (generatorJet δ v) * (generatorJet δ v) = 0 := by
  letI := jetAlgebra (I := I) δ
  intro v
  apply TrivSqZeroExt.ext
  · exact ExteriorAlgebra.ι_sq_zero v
  · exact ExteriorAlgebra.ι_add_mul_swap v (coords δ v)

set_option synthInstance.maxHeartbeats 50000 in
/-- Algebraic first jet. Its second component differentiates coefficients
while killing the unit-basis exterior generators. -/
def jetAux :
    letI := jetAlgebra (I := I) δ
    Forms R I →ₐ[R] Jets R I := by
  letI := jetAlgebra (I := I) δ
  exact (ExteriorAlgebra.lift R) ⟨generatorJet (I := I) δ, generatorJet_sq (I := I) δ⟩

def jet : Forms R I →+* Jets R I := by
  letI := jetAlgebra (I := I) δ
  exact (jetAux (I := I) δ).toRingHom

theorem jet_scalar (r : R) :
    jet δ (algebraMap R (Forms R I) r) = scalarJet δ r := by
  letI := jetAlgebra (I := I) δ
  exact (jetAux (I := I) δ).commutes r

theorem jet_ι (v : I → R) :
    jet δ (ExteriorAlgebra.ι R v) = (ExteriorAlgebra.ι R v, ExteriorAlgebra.ι R (coords δ v)) := by
  letI := jetAlgebra (I := I) δ
  exact ExteriorAlgebra.lift_ι_apply R (generatorJet (I := I) δ) (generatorJet_sq (I := I) δ) v

theorem jet_fst (x : Forms R I) : (jet δ x).fst = x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => exact congrArg TrivSqZeroExt.fst (jet_scalar (I := I) δ r)
  | add x y hx hy => rw [(jet (I := I) δ).map_add, TrivSqZeroExt.fst_add, hx, hy]
  | ι_mul x v hx =>
    change (jet δ (ExteriorAlgebra.ι R v * x)).fst = _
    rw [map_mul, TrivSqZeroExt.fst_mul, jet_ι, hx]
    rfl

noncomputable def coeffDer : Forms R I →+ Forms R I where
  toFun x := (jet δ x).snd
  map_zero' := by rw [(jet (I := I) δ).map_zero, TrivSqZeroExt.snd_zero]
  map_add' x y := by rw [(jet (I := I) δ).map_add, TrivSqZeroExt.snd_add]

theorem coeffDer_scalar (r : R) :
    coeffDer δ (algebraMap R (Forms R I) r) = algebraMap R (Forms R I) (δ r) :=
  congrArg TrivSqZeroExt.snd (jet_scalar (I := I) δ r)

theorem coeffDer_ι (v : I → R) :
    coeffDer δ (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R (coords δ v) :=
  congrArg TrivSqZeroExt.snd (jet_ι δ v)

theorem coeffDer_mul (x y : Forms R I) :
    coeffDer δ (x * y) = x * coeffDer δ y + coeffDer δ x * y := by
  change (jet δ (x * y)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, jet_fst, jet_fst]
  rfl

theorem coeffDer_smul (r : R) (x : Forms R I) :
    coeffDer δ (r • x) = r • coeffDer δ x + δ r • x := by
  simp only [Algebra.smul_def, coeffDer_mul, coeffDer_scalar]

end Jets

section Differential

variable {R I : Type*} [CommRing R]

abbrev contraction (a : Module.Dual R (I → R)) :
    Module.End R (Forms R I) := CliffordAlgebra.contractLeft a

theorem contraction_leibniz (a : Module.Dual R (I → R)) (x y : Forms R I) :
    contraction a (x * y) =
      contraction a x * y + CliffordAlgebra.involute x * contraction a y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [contraction, CliffordAlgebra.contractLeft_algebraMap_mul,
      CliffordAlgebra.contractLeft_algebraMap, zero_mul, zero_add,
      AlgHom.commutes]
  | add x z hx hz =>
    simp only [add_mul, map_add, hx, hz]; abel
  | ι_mul x v hx =>
    simp only [mul_assoc (CliffordAlgebra.ι _ v),
      contraction, CliffordAlgebra.contractLeft_ι_mul, hx,
      map_mul, CliffordAlgebra.involute_ι, sub_mul, smul_mul_assoc,
      mul_add, neg_mul]
    abel

variable {k : Type*} [CommRing k] [Algebra k R]
  (δ : Derivation k R R)

theorem coeffDer_contraction (a a' : Module.Dual R (I → R))
    (rules : ∀ v, δ (a v) = a' v + a (coords δ v)) (x : Forms R I) :
    coeffDer δ (contraction a x) =
      contraction a (coeffDer δ x) + contraction a' x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [contraction, CliffordAlgebra.contractLeft_algebraMap,
      map_zero, coeffDer_scalar, add_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | ι_mul x v hx =>
    simp only [contraction, CliffordAlgebra.contractLeft_ι_mul, map_sub,
      coeffDer_smul, coeffDer_mul, coeffDer_ι, map_add,
      CliffordAlgebra.contractLeft_ι_mul, hx, rules, add_smul, mul_add]
    abel

end Differential

section Hessian

variable {k R I : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [Fintype I]

/-- The dual of the tuple of values of d on the exterior generators. -/
def row (w : Option I → R) : Module.Dual R (Option I → R) :=
  ∑ i, w i • LinearMap.proj i

theorem row_apply (w v : Option I → R) : row w v = ∑ i, w i * v i := by
  simp only [row, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]

theorem row_basis [DecidableEq I] (w : Option I → R) (i : Option I) :
    row w (Pi.single i 1) = w i := by
  rw [row_apply]
  simp [Pi.single_apply, mul_ite]

theorem row_deriv (δ : Derivation k R R) (w v : Option I → R) :
    δ (row w v) = row (fun i ↦ δ (w i)) v + row w (coords δ v) := by
  simp only [row_apply, map_sum, δ.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    coords, mul_comm, add_comm]

def discard0 (w : Option I → R) : Option I → R := fun
  | none => 0
  | some i => w (some i)

theorem row_split0 (w : Option I → R) :
    row w = w none • LinearMap.proj none + row (discard0 w) := by
  apply LinearMap.ext
  intro v
  simp only [row_apply, Fintype.sum_option, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, discard0, smul_eq_mul, zero_mul, zero_add]

/-- The null-homotopy for one Hessian column on the diagonal of Lemma 2.2.
Here w none = uF, w (some i) = uFᵢ and δ is ∂ⱼ, with δ(u) = 0.
The column has zero entry in the none slot. No continuity is assumed. -/
theorem hessian_homotopy [DecidableEq I] (δ : Derivation k R R) (w : Option I → R) (j : I)
    (weight : δ (w none) = w (some j)) (v : Forms R (Option I))
    (closed : contraction (row w) v = 0) :
    contraction (row (discard0 (fun i ↦ δ (w i)))) v =
      -contraction (row w)
        (coeffDer δ v +
          ExteriorAlgebra.ι R (Pi.single (some j) 1) * contraction (LinearMap.proj none) v) := by
  have h := coeffDer_contraction δ (row w) (row (fun i ↦ δ (w i))) (row_deriv δ w) v
  rw [closed, map_zero, row_split0 (fun i ↦ δ (w i))] at h
  simp only [contraction, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, weight] at h
  have hc : contraction (row w) (contraction (LinearMap.proj none) v) = 0 := by
    exact (CliffordAlgebra.contractLeft_comm _ _ v).trans (by rw [closed, map_zero, neg_zero])
  have hw : contraction (row w)
      (ExteriorAlgebra.ι R (Pi.single (some j) 1) * contraction (LinearMap.proj none) v) =
      w (some j) • contraction (LinearMap.proj none) v := by
    rw [contraction, CliffordAlgebra.contractLeft_ι_mul, row_basis, ← contraction, hc,
      mul_zero, sub_zero]
  rw [map_add, hw]
  exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc, add_comm] at h; exact h.symm)

end Hessian

#print axioms jet
#print axioms contraction_leibniz
#print axioms coeffDer_contraction
#print axioms hessian_homotopy

end

end HigherReconstruction.KoszulHessian
