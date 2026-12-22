import HigherReconstruction.HR67OriginalDeletedMoserFiniteCut
import HigherReconstruction.HR67OriginalMarkedListedApplication
import HigherReconstruction.GRRelabel
import HigherReconstruction.GJRead

/-! Multiplication on the actual deleted target of the same original marked
presentation reads as ordered multiplication in every finite Moser word cut
on the chosen relabeling. Only the surviving degree-zero coefficients are read. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg Moser Moser.InverseLimit
open CompletedPathProduct (sumCuts sumCuts_congr)
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)
    {K : Type} [Fintype K] (L : PCDual.GZ.Relabel P.q none (PCDual.GZ.bouquet K))

theorem originalDeletedMoserTargetFiniteMul (N : ℕ)
    (x y : (PCDual.GZ.gamma P.q).Miss (none : Option Unit) → k) :
    letI := P.fin
    let T := (Literal.presentation (none : Option Unit) P.E P.W P.normal P.reverse_rule P.time_rule).target
    trunc (N+1) (Relabel.originalDeletedMoserWordSeries L (T.ambient.mul x y)) =
      jMul (trunc (N+1) (Relabel.originalDeletedMoserWordSeries L x))
        (trunc (N+1) (Relabel.originalDeletedMoserWordSeries L y)) := by
  letI := P.fin
  let T := (Literal.presentation (none : Option Unit) P.E P.W P.normal P.reverse_rule P.time_rule).target
  let F := L.graded.transport k
  let G := L.image P.normal T
  let X : WordSeries k K := Relabel.originalDeletedMoserWordSeries L x
  let Y : WordSeries k K := Relabel.originalDeletedMoserWordSeries L y
  change trunc (N+1) (Relabel.originalDeletedMoserWordSeries L (T.ambient.mul x y)) =
    jMul (trunc (N+1) X) (trunc (N+1) Y)
  have hmul : F (T.ambient.mul x y) = G.ambient.mul (F x) (F y) := by
    change F (T.ambient.mul x y) = Carry.mul F T.ambient (F x) (F y)
    exact (Carry.mul_apply F T.ambient x y).symm
  have hread (z : (PCDual.GZ.gamma P.q).Miss (none : Option Unit) → k) (w : List K) :
      Jacobi.readList k K (Relabel.originalDeletedMoserWordSeries L z).val w =
        Jacobi.coeff k K (F z) w :=
    (Relabel.originalDeletedMoserWordCoeff L z w).trans
      (L.graded.transport_at z (wordPoint w).val).symm
  have hseries : Relabel.originalDeletedMoserWordSeries L (T.ambient.mul x y) = fMul X Y := by
    apply Subtype.ext
    apply Jacobi.eq_of_read
      (Relabel.originalDeletedMoserWordSeries L (T.ambient.mul x y)).property (fMul X Y).property
    funext w
    change Jacobi.readList k K
        (Relabel.originalDeletedMoserWordSeries L (T.ambient.mul x y)).val w =
      Jacobi.readList k K (Moser.times X.val Y.val) w
    calc
      _ = Jacobi.coeff k K (G.ambient.mul (F x) (F y)) w := by
        rw [hread, hmul]
      _ = sumCuts (fun l t => Jacobi.coeff k K (F x) l * Jacobi.coeff k K (F y) t) w :=
        Jacobi.read_product G (F x) (F y) w
      _ = sumCuts (fun l t => Jacobi.readList k K X.val l * Jacobi.readList k K Y.val t) w := by
        apply sumCuts_congr
        intro l t _
        exact (congrArg₂ (fun u v : k => u * v) (hread x l) (hread y t)).symm
      _ = _ := (Jacobi.convolution_value X.property Y.property w).symm
  exact (congrArg (trunc (N+1)) hseries).trans (trunc_mul (N+1) X Y)

#print axioms originalDeletedMoserTargetFiniteMul
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
