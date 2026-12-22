import HigherReconstruction.MoserActualPencilVariation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.List.OfFn

/-! The fixed target of the common pencil is finite-dimensional because
the actual jets have only the finitely many word coefficients of length
strictly less than the cutoff. -/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

variable {k X : Type*} [Field k]

abbrev JetIndex (X : Type*) (n : ℕ) := Σ i : Fin n, Fin i.val → X

def coefficientMap (n : ℕ) : JetVec k X n →ₗ[k] (JetIndex X n → k) where
  toFun P i := P.val i.1 (List.ofFn i.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficient_injective (n : ℕ) :
    Function.Injective (coefficientMap (k := k) (X := X) n) := by
  intro P Q h
  apply Subtype.ext
  funext d
  ext u
  by_cases hu : u.length = d.val
  · let a : Fin d.val → X := fun i => u.get (Fin.cast hu.symm i)
    have lift (m : ℕ) (h : u.length = m) :
        List.ofFn (fun i : Fin m => u.get (Fin.cast h.symm i)) = u := by
      subst m
      exact List.ofFn_get u
    have he : List.ofFn a = u := lift d.val hu
    have eq := congrFun h ⟨d,a⟩
    change P.val d (List.ofFn a) = Q.val d (List.ofFn a) at eq
    rw [he] at eq
    exact eq
  · have hn : wt (fun _ : X => 1) u ≠ d.val := by rwa [unitWeight]
    rw [homogeneous_support (P.property d) hn, homogeneous_support (Q.property d) hn]

instance [Fintype X] (n : ℕ) : FiniteDimensional k (JetVec k X n) :=
  FiniteDimensional.of_injective (coefficientMap n) (coefficient_injective n)

instance [Fintype X] (n : ℕ) : FiniteDimensional k (CyclicJet k X n) :=
  FiniteDimensional.of_surjective (cyclicProj k X n) cyclicProj_surj

theorem finite_tangent [Fintype X] [DecidableEq X] (W : WordSeries k X) (n : ℕ) :
    FiniteDimensional k (cyclicImageSubmodule n (wideIdeal W)) := inferInstance

#print axioms coefficient_injective
#print axioms finite_tangent

end HigherReconstruction.Moser.InverseLimit
