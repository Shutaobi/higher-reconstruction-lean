import HigherReconstruction.HR67GZLiteralPrimitiveAndPrefixDifferential
import HigherReconstruction.HR67OriginalMarkedNativeReverseLengthReassembly

/-! The original forward–reverse word on the same marked differential.
At the matching original prefix its output coefficient of length
n+1 is the reverse gradient coefficient of suffix length n, hence
comes from the literal length n+1 potential component. The prime
marks, word order, and old P.W have not changed. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)

omit [FiniteDimensional k (R ⧸ maximalIdeal R)] in
theorem originalForwardReverse_d_length_at_prefix (f b : P.J) (hm : P.q.dst f = P.q.dst b)
    (w : List (Letter (Option Unit) P.J))
    (hw : (PCDual.GZ.gamma P.q).Composable (P.q.dst f) w) :
    P.E.d (atom (P.q.src f) [original f, reverse b])
      ⟨P.q.src f, original f :: w, ⟨rfl, hw⟩⟩ =
    originalReverseGradientAtLength P.q P.W b w.length ⟨⟨P.q.dst f, w, hw⟩, rfl⟩ := by
  have hf : (PCDual.GZ.gamma P.q).Composable (P.q.src f) [original f, reverse b] :=
    ⟨rfl,hm.symm,trivial⟩
  have hprod : prod
      (atom (k:=k) (q:=PCDual.GZ.gamma P.q) (P.q.src f) [original f])
      (atom (P.q.dst b) [reverse b]) = atom (P.q.src f) [original f, reverse b] := by
    rw [← hm]
    exact atom_cons _ _ _ hf
  rw [← hprod, originalDegreeZeroAtom_left_d P.E _ _ rfl]
  have hcut := originalLiteralPrefix_atom_coeff (q:=PCDual.GZ.gamma P.q)
    (P.E.d (atom (P.q.dst b) [reverse b])) (original f) (original f) (P.q.src f) w
    (show (PCDual.GZ.gamma P.q).Composable (P.q.src f) (original f :: w) from ⟨rfl, hw⟩)
  refine (hcut.trans (if_pos rfl)).trans ?_
  let p : {p : (PCDual.GZ.gamma P.q).Path // p.arrows.length = w.length} :=
    ⟨⟨P.q.dst f, w, hw⟩, rfl⟩
  change P.E.d (atom (P.q.dst b) [reverse b]) p.val =
    originalReverseGradientAtLength P.q P.W b w.length p
  have hv : chart.values (originalPCReverse P.E b) =
      atom (k:=k) (q:=PCDual.GZ.gamma P.q) (P.q.dst b) [reverse b] :=
    (originalPCReverse_coeff P.E b).trans
      ((gamma_monomial_single (k:=k) (q:=P.q) (P.q.dst b) [reverse b]).symm.trans
        (monomial_atom (k:=k) (q:=PCDual.GZ.gamma P.q) (P.q.dst b) [reverse b]))
  have hp := P.E.read_d (none : Option Unit) (originalPCReverse P.E b)
  rw [hv] at hp
  rw [← hp]
  exact originalReverse_PC_length_read a res P b w.length p

#print axioms originalForwardReverse_d_length_at_prefix
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
