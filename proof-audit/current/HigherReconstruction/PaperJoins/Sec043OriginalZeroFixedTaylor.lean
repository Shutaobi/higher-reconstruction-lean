import HigherReconstruction.PaperJoins.Sec043OriginalZeroUnitContraction
import HigherReconstruction.HHPrimitiveCut

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap

universe u
variable {k : Type u} [Field k]

/-- The nonzero branch of the ordinary split supplies the hypothesis for
HomBasis.choose on the *total* original algebra, not conversely. -/
theorem originalTotalNontrivial (X : Negative k) [Nontrivial (X.Trunc 0)] :
    Nontrivial X.D.T := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro e
  apply (zero_ne_one : (0 : X.Trunc 0) ≠ 1)
  simpa only [map_zero, map_one] using congrArg (X.projCut 0) e

/-- Original H^j has suspended degree j-1. -/
abbrev cohomBarGrade (I : ℤ → Type u) (a : Sigma I) : ℤ := a.1 - 1

private theorem zeroBasisIndex (X : Negative k) (hx : Subsingleton (H X.D 0))
    {I : ℤ → Type u} (b : ∀ j, Module.Basis (I j) k (H X.D j)) : IsEmpty (Sigma I) :=
  ⟨fun a => (b a.1).ne_zero a.2 ((originalZeroAllDegrees X hx a.1).elim _ _)⟩

private theorem zeroOutputs {I J : Type u} [IsEmpty J] (f : Arrays k I J) : f = 0 := by
  funext w
  apply Finsupp.ext
  intro j
  exact isEmptyElim j

private theorem onScalarWord {I J : Type u} (f : Arrays k I J) :
    expand f (1 : Words k I) = 1 := expand_empty f

private theorem zeroWordInverse {I J : Type u} [IsEmpty I]
    (f : Arrays k I J) (g : Arrays k J I) :
    (expand g).comp (expand f) = LinearMap.id := by
  apply ext_word
  intro w
  cases w with
  | nil =>
      change expand g (expand f (1 : Words k I)) = 1
      simp only [onScalarWord]
  | cons i _ => exact isEmptyElim i

private theorem zeroWordSquare {I J L N : Type u} [IsEmpty I]
    (f : Arrays k I J) (g : Arrays k J N) (h : Arrays k I L) (p : Arrays k L N) :
    (expand g).comp (expand f) = (expand p).comp (expand h) := by
  apply ext_word
  intro w
  cases w with
  | nil =>
      change expand g (expand f (1 : Words k I)) = expand p (expand h (1 : Words k I))
      simp only [onScalarWord]
  | cons i _ => exact isEmptyElim i

private theorem zeroInsertion {I : Type u} [IsEmpty I] (g : I → ℤ) (m : Arrays k I I) :
    insertionBar g m = 0 := by
  apply ext_word
  intro w
  cases w with
  | nil => exact (insertionBar_word g m []).trans (by rfl)
  | cons i _ => exact isEmptyElim i

/-- Degenerate analogue of the uncurved, two-sided whole-bar conditions in
Rebase.Extension, on arbitrary bases of the *actual* minimal graded spaces.
The prescribed Taylor array is not reconstructed from its H^0. There is no
distinguished nonzero basis letter for a zero unit, so the output is not an
inhabitant of the nondegenerate structure Rebase.Iso. -/
theorem originalZeroFixedTaylor (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hA : Subsingleton (X.Trunc 0)) {I J : ℤ → Type u}
    (bX : ∀ j, Module.Basis (I j) k (H X.D j))
    (bY : ∀ j, Module.Basis (J j) k (H Y.D j))
    (m : Arrays k (Sigma I) (Sigma I)) (n : Arrays k (Sigma J) (Sigma J))
    (d : ℤ)
    (a : Arrays k (Cut.Index (cohomBarGrade I) (1-d))
                  (Cut.Index (cohomBarGrade J) (1-d))) :
    a = 0 ∧ ∃ (u : Arrays k (Sigma I) (Sigma J)) (v : Arrays k (Sigma J) (Sigma I)),
      u = 0 ∧ v = 0 ∧
      (insertionBar (cohomBarGrade J) n).comp (expand u) =
        (expand u).comp (insertionBar (cohomBarGrade I) m) ∧
      (insertionBar (cohomBarGrade I) m).comp (expand v) =
        (expand v).comp (insertionBar (cohomBarGrade J) n) ∧
      (expand v).comp (expand u) = LinearMap.id ∧
      (expand u).comp (expand v) = LinearMap.id ∧
      (expand (Cut.down k (cohomBarGrade J) (1-d))).comp (expand u) =
        (expand a).comp (expand (Cut.down k (cohomBarGrade I) (1-d))) := by
  have hx : Subsingleton (H X.D 0) :=
    ⟨fun x y => (baseLabel_bijective X).injective (hA.elim _ _)⟩
  have hy : Subsingleton (H Y.D 0) :=
    ⟨fun x y => (baseLabel_bijective Y).injective (θ.symm.injective (hA.elim _ _))⟩
  letI : IsEmpty (Sigma I) := zeroBasisIndex X hx bX
  letI : IsEmpty (Sigma J) := zeroBasisIndex Y hy bY
  letI : IsEmpty (Cut.Index (cohomBarGrade J) (1-d)) := ⟨fun a => isEmptyElim a.val⟩
  refine ⟨zeroOutputs a, 0, 0, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [zeroInsertion, LinearMap.zero_comp, LinearMap.comp_zero]
  · simp only [zeroInsertion, LinearMap.zero_comp, LinearMap.comp_zero]
  · exact zeroWordInverse _ _
  · exact zeroWordInverse _ _
  · exact zeroWordSquare _ _ _ _

#print axioms originalTotalNontrivial
#print axioms originalZeroFixedTaylor
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
