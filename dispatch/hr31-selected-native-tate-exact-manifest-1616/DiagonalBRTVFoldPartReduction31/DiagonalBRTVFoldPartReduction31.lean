import HigherReconstruction.DiagonalBRTVUnfold
import HigherReconstruction.DiagonalBRTVQuotient

/-! Coefficient reduction on the actual Fold parts, using their checked
native row readback and the specified hypersurface map P → R. In
particular the kernel in every part is exactly multiplication by F,
not an arbitrary stipulated coordinate quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open DiagonalTower PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet DiagonalRight
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I}
variable (s : Fibre k R F) (U : Probe (P k I) (curvature F)) (n : ℤ)

def foldPartReduce31 (x : U.obj.part n) : Fold.Row U n → R :=
  fun i => s.π (Fold.read U n x i)

omit [Fintype I] in
theorem foldPartReduce31_add (x y : U.obj.part n) (i : Fold.Row U n) :
    foldPartReduce31 s U n (x+y) i = foldPartReduce31 s U n x i + foldPartReduce31 s U n y i := by
  simp only [foldPartReduce31, map_add, Pi.add_apply]

omit [Fintype I] in
theorem foldPartReduce31_smul (a : P k I) (x : U.obj.part n) (i : Fold.Row U n) :
    foldPartReduce31 s U n (a • x) i = s.π a * foldPartReduce31 s U n x i := by
  simp only [foldPartReduce31, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]

omit [Fintype I] in
theorem foldPartReduce31_onto : Function.Surjective (foldPartReduce31 s U n) := by
  intro y
  let b : Fold.Row U n → P k I := fun i => (s.onto (y i)).choose
  obtain ⟨x,hx⟩ := Fold.surjective U n b
  refine ⟨x, funext fun i => ?_⟩
  exact (congrArg (fun z : P k I => s.π z) (congrFun hx i)).trans ((s.onto (y i)).choose_spec)

omit [Fintype I] in
theorem foldPartReduce31_ker (x : U.obj.part n) :
    foldPartReduce31 s U n x = 0 ↔ ∃ a : U.obj.part n, F • a = x := by
  constructor
  · intro hx
    have h : ∀ i : Fold.Row U n, ∃ a : P k I, Fold.read U n x i = F * a := by
      intro i
      exact Ideal.mem_span_singleton.mp ((s.eq_zero _).mp (congrFun hx i))
    let b : Fold.Row U n → P k I := fun i => (h i).choose
    obtain ⟨a,ha⟩ := Fold.surjective U n b
    refine ⟨a, Fold.injective U n (funext fun i => ?_)⟩
    have hi := congrFun ha i
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hi]
    exact (h i).choose_spec.symm
  · rintro ⟨a,rfl⟩
    funext i
    change foldPartReduce31 s U n (F • a) i = (0 : R)
    rw [foldPartReduce31_smul, s.kill, zero_mul]

omit [Fintype I] in
theorem foldPartF_smul_injective31 (hF : F ≠ 0) :
    Function.Injective (fun x : U.obj.part n => F • x) := by
  intro x y h
  apply Fold.injective U n
  funext i
  have he := congrArg (fun z : U.obj.part n => Fold.read U n z i) h
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at he
  exact mul_left_cancel₀ hF he

#print axioms foldPartReduce31_add
#print axioms foldPartReduce31_smul
#print axioms foldPartReduce31_onto
#print axioms foldPartReduce31_ker
#print axioms foldPartF_smul_injective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
