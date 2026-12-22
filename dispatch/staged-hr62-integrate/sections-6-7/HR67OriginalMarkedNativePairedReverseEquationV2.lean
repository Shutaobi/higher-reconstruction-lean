import HigherReconstruction.HR67OriginalMarkedListedApplication
import HigherReconstruction.HR67GZOriginalPCReverseRecipe

/-! VdB's signed circular coefficient formula, on the same original
pre-deletion PC differential already carried by the marked input P.
Its output is an actual boundary with the reverse letter as witness.
No external choice of a second cyclic basis or Raw arrow is identified. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
namespace OriginalSingleCurveHZeroInput

variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)

theorem originalReverse_eq10_9 (j : P.J) (p : (PCDual.GZ.gamma P.q).Path) :
    (P.E.differential.pathChart (none : Option Unit)).values
      (((P.E.differential.pc (none : Option Unit)).space.data.pc.d)
        (originalPCReverse P.E j)) p =
      originalNegativeReverseCoeff P.q (-P.W) j p := by
  letI : Fintype P.J := P.fin
  have hr (b : P.J) (z : (PCDual.GZ.gamma P.q).Path) :
      P.E.d (PCDual.GZ.Literal.single (q:=P.q) (P.q.dst b) [reverse b]) z =
        -gradient P.q (-P.W) b z := by
    rw [gradient_neg, neg_neg]
    exact P.reverse_rule b z
  exact ((originalPCReverse_d_read P.E (-P.W)).mpr hr) j p

theorem originalReverse_eq10_9_boundary (j : P.J) :
    degreeProjection 0 (originalNegativeReverseCoeff P.q (-P.W) j) ∈ boundariesZero P.E := by
  let x : (PCDual.GZ.gamma P.q).Path → k := chart.values (originalPCReverse P.E j)
  have hx : homogeneous (-1) x := originalPCReverse_degree P.E j
  have hd : P.E.d x = originalNegativeReverseCoeff P.q (-P.W) j := by
    calc
      _ = (P.E.differential.pathChart (none : Option Unit)).values
          (((P.E.differential.pc (none : Option Unit)).space.data.pc.d)
            (originalPCReverse P.E j)) :=
        (P.E.read_d (none : Option Unit) (originalPCReverse P.E j)).symm
      _ = _ := funext (originalReverse_eq10_9 a res P j)
  refine ⟨degreeProjection (-1) x, ?_⟩
  change degreeProjection 0 (P.E.d (extendLinear (-1) (degreeProjection (-1) x))) = _
  rw [extend_project (-1) hx, hd]

theorem originalReverse_eq10_9_oldEnd_zero (j : P.J) :
    P.α ((boundariesZero P.E).mkQ
      (degreeProjection 0 (originalNegativeReverseCoeff P.q (-P.W) j))) = 0 := by
  have h : (boundariesZero P.E).mkQ
      (degreeProjection 0 (originalNegativeReverseCoeff P.q (-P.W) j)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (originalReverse_eq10_9_boundary a res P j)
  exact (congrArg (fun z : (hZeroAlgebra P.E).T => P.α z) h).trans (map_zero P.α)

#print axioms originalReverse_eq10_9
#print axioms originalReverse_eq10_9_boundary
#print axioms originalReverse_eq10_9_oldEnd_zero
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
