import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Rectangular left inverse over the coefficient field -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet
variable {k T U : Type*} [Field k] [Fintype T] [Fintype U]
  [DecidableEq T] [DecidableEq U] {V : Matrix U T k} {J : Matrix T U k}

theorem mul_left (h : V * J = 1) : Function.LeftInverse V.toLin' J.toLin' := by
  intro x
  change (V.toLin'.comp J.toLin') x = _
  rw [← Matrix.toLin'_mul,h,Matrix.toLin'_one,LinearMap.id_apply]

theorem rank_le (h : V * J = 1) : Fintype.card U ≤ Fintype.card T := by
  have e := LinearMap.finrank_le_finrank_of_injective (mul_left h).injective
  simpa only [Module.finrank_pi] using e

theorem mul_reverse (h : V * J = 1) (e : Fintype.card U = Fintype.card T) : J * V = 1 := by
  have onto : Function.Surjective J.toLin' := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa only [Module.finrank_pi] using e)).mp (mul_left h).injective
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_one]
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := onto x
  exact congrArg J.toLin' (mul_left h x)

#print axioms rank_le
#print axioms mul_reverse
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet
end
