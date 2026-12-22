import HigherReconstruction.MoserFormalTransportEquations
import HigherReconstruction.MoserFormalJetAugment

/-! Exact formal-point lift of the truncated-word transporter equations. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit
open Matrix Finset Finset.Nat MvPolynomial
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Moser.Pencil
open HigherReconstruction.Moser.MatrixSystem
open scoped Matrix PowerSeries

variable {k X j c i o : Type*} [Field k] {n : ℕ}

def transportDatum (b : Module.Basis j k (JetVec k X n))
    (d : Module.Basis c k (CyclicJet k X n)) [Fintype j] [DecidableEq j] [Fintype c]
    (W V : WordSeries k X) (t : k) : Datum k j c where
  mul p q a := b.repr (jProduct (b p) (b q)) a
  unit a := b.repr (trunc n fUnit : JetVec k X n) a
  aug a := augWordLin k X n (b a)
  proj := LinearMap.toMatrix b d (cyclicProj k X n)
  left a := d.repr (cyclicCut n W) a
  velocity a := d.repr (cyclicCut n V - cyclicCut n W) a
  target a := d.repr (jetPencil W V n t) a

variable [CharZero k] [Fintype j] [DecidableEq j] [Fintype c] [DecidableEq c]
variable [Fintype X] [DecidableEq X] [Fintype i] [Fintype o] [DecidableEq o]

omit [Fintype X] [DecidableEq X] in
theorem formal_aug_columns (b : Module.Basis j k (JetVec k X n))
    (D : ℕ → AugJetDerivation k X n) (q : j) :
    (∑ p, PowerSeries.C (augWordLin k X n (b p)) *
      matSeries b (backward (fun r => (D r).toLin)) p q) =
      PowerSeries.C (augWordLin k X n (b q)) := by
  have h := backward_aug D (b q)
  apply PowerSeries.ext
  intro s
  simp only [map_sum, PowerSeries.coeff_C_mul, matSeries, PowerSeries.coeff_mk,
    LinearMap.toMatrixAlgEquiv_apply, PowerSeries.coeff_C]
  let A := augWordLin k X n
  let G := backward (fun r => (D r).toLin)
  change (∑ p, A (b p) * b.repr (G s (b q)) p) = if s=0 then A (b q) else 0
  have eq (x : JetVec k X n) : (∑ p, A (b p) * b.repr x p) = A x := by
    rw [← b.sum_repr x] at ⊢
    conv_rhs => rw [map_sum]
    simp only [map_smul, smul_eq_mul, b.sum_repr]
    exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
  rw [eq]
  exact congrFun h s

omit [Fintype X] [DecidableEq X] in
theorem formal_unit_vector (b : Module.Basis j k (JetVec k X n))
    (D : ℕ → AugJetDerivation k X n) :
    matSeries b (backward (fun r => (D r).toLin)) *ᵥ
      (fun a => PowerSeries.C (b.repr (trunc n fUnit : JetVec k X n) a)) =
      (fun a => PowerSeries.C (b.repr (trunc n fUnit : JetVec k X n) a)) := by
  let G := backward (fun r => (D r).toLin)
  let E : JetVec k X n := trunc n fUnit
  rw [← vecSeries_constant, ← vecSeries_eval]
  have iden : binConv evalPair G (constant E) = runAt G E := by
    funext s
    unfold binConv
    rw [Finset.sum_eq_single_of_mem (s, 0) (by simp)]
    · simp [constant, evalPair, runAt]
    · intro a ha hne
      have hz : a.2 ≠ 0 := by
        intro h
        apply hne
        rw [mem_antidiagonal, h, add_zero] at ha
        exact Prod.ext ha h
      simp [constant, evalPair, hz]
  change vecSeries b (binConv evalPair G (constant E)) = vecSeries b (constant E)
  rw [iden, backward_unit D]

theorem formal_transport_point (W V : WordSeries k X)
    (eq : jac wOne W.val = jac wOne V.val)
    (mem : PiNI wOne (jac wOne W.val) (V.val-W.val))
    (b : Module.Basis j k (JetVec k X n))
    (d : Module.Basis c k (CyclicJet k X n))
    (e : Module.Basis o k (TangentTarget W n))
    (D : i → AugJetDerivation k X n) (B : Matrix i o k) (t : k)
    (good : (((1-t) • chartMatrix W V eq e D 0 + t • chartMatrix W V eq e D 1)*B).det ≠ 0) :
    ∃ z : Coords j c → PowerSeries k,
      (∀ p ∈ equations (transportDatum b d W V t), aeval z p = 0) ∧
      z (.inl PUnit.unit) = PowerSeries.C t + PowerSeries.X := by
  let Q : ℕ → AugJetDerivation k X n :=
    fun s => sumDeriv D (actualFormalChart W V eq e D B t (chosenVelocity W V mem) s)
  let G := matSeries b (backward (fun r => (Q r).toLin))
  let H := matSeries b (forward (fun r => (Q r).toLin))
  let U := matSeries d (backward (fun r => (Q r).toCyclic))
  let T := PowerSeries.C t + PowerSeries.X
  refine ⟨coordinates T G H U, (equations_iff ..).mpr ?_, rfl⟩
  intro v
  rcases v with (⟨a,m⟩ | ⟨a,p,q⟩ | a | q | ⟨a,q⟩ | a)
  · exact congrFun (congrFun (backward_inverse_matrix b (fun r => (Q r).toLin)) a) m
  · exact congrFun (actual_mul_matrix_eq b Q p q) a
  · exact congrFun (formal_unit_vector b Q) a
  · exact formal_aug_columns b Q q
  · exact congrFun (congrFun (proj_matrix_intertwine b d Q) a) q
  · have ev := actual_pencil_matrix_eq W V eq mem e d D B t good
    change (U *ᵥ (fun p => PowerSeries.C (d.repr (cyclicCut n W) p) +
      T * PowerSeries.C (d.repr (cyclicCut n V - cyclicCut n W) p))) a =
        PowerSeries.C (d.repr (jetPencil W V n t) a)
    change U *ᵥ (fun p => PowerSeries.C (d.repr (jetPencil W V n t) p) +
      PowerSeries.X * PowerSeries.C (d.repr (cyclicCut n V - cyclicCut n W) p)) = _ at ev
    rw [← congrFun ev a]
    apply congrArg (fun arr => (U *ᵥ arr) a)
    funext a
    simp only [jetPencil, map_add, map_smul, map_sub,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, T]
    simp only [map_mul, map_sub, map_one]
    ring

#print axioms formal_transport_point
end HigherReconstruction.Moser.InverseLimit
