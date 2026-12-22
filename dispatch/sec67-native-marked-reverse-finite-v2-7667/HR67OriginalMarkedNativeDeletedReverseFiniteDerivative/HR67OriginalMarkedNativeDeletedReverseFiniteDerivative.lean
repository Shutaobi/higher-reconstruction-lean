import HigherReconstruction.HR67OriginalMarkedNativeReverseLengthReassembly
import HigherReconstruction.HR67OriginalDeletedZeroShortWords
import HigherReconstruction.HR67OriginalDeletedChosenPotentialFiniteDerivative
import HigherReconstruction.GZLiteralFiniteCut

/-! A finite read of the actual target reverse differential. The same
relabeling and the same original potential give the finite derivative;
no lift of a source differential through a different quiver is asserted. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg Moser Moser.InverseLimit
open scoped Classical

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
namespace OriginalSingleCurveHZeroInput
variable {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D)
    {K : Type} (L : PCDual.GZ.Relabel P.q none (PCDual.GZ.bouquet K))

theorem originalReverse_PC_deletedFiniteDerivativeCoeff (j : K) (N : ℕ)
    (w : List K) (hw : w.length ≤ N) :
    Literal.reduce (PCDual.GZ.gamma P.q) N
      ((P.E.differential.pathChart (none : Option Unit)).values
        (((P.E.differential.pc (none : Option Unit)).space.data.pc.d) (originalPCReverse P.E (L.a j))))
      ⟨(L.graded.forward (wordPoint w).val).val, (Relabel.originalDeletedZeroWord_length L w).le.trans hw⟩ =
    (polyJet (N+1) (deriv k j
      (flatten (trunc (N+2) (Relabel.originalDeletedChosenPotentialWordSeries L P.normal))))).val
        ⟨w.length,Nat.lt_succ_of_le hw⟩ w := by
  let p : (PCDual.GZ.gamma P.q).Path := (L.graded.forward (wordPoint w).val).val
  have hp : p.arrows.length = w.length := Relabel.originalDeletedZeroWord_length L w
  let z : {p₀ : (PCDual.GZ.gamma P.q).Path // p₀.arrows.length = w.length} := ⟨p,hp⟩
  have hs : p.start = P.q.dst (L.a j) := by
    change L.v PUnit.unit = P.q.dst (L.a j)
    exact (L.dst j).symm
  have har : p.arrows = (w.map L.a).map (PCDual.GZ.original (I:=Option Unit)) := by
    calc
      _ = w.map (fun b : K => PCDual.GZ.original (I:=Option Unit) (L.a b)) :=
        Relabel.originalDeletedZeroWord_arrows L w
      _ = _ := by
        rw [List.map_map]
        have hfun : (fun b : K => PCDual.GZ.original (I:=Option Unit) (L.a b)) =
            PCDual.GZ.original (I:=Option Unit) (J:=P.J) ∘ L.a :=
          funext (fun _ => rfl)
        exact congrArg (fun f : K → PCDual.GZ.Letter (Option Unit) P.J => w.map f) hfun
  calc
    _ = originalReverseGradientAtLength P.q P.W (L.a j) w.length z :=
      originalReverse_PC_length_read a res P (L.a j) w.length z
    _ = gradient P.q P.W (L.a j) p :=
      originalReverseGradientAtLength_eq P.q P.W (L.a j) w.length z
    _ = deriv k (L.a j) (P.W (w.length+1)) (w.map L.a) := by
      simpa only [List.length_map] using
        (gradient_letter P.q P.W (L.a j) p hs (w.map L.a) har)
    _ = _ :=
      (Relabel.originalDeletedChosenPotential_finiteDerivCoeff L P.normal j N
        ⟨w.length,Nat.lt_succ_of_le hw⟩ w).symm

#print axioms originalReverse_PC_deletedFiniteDerivativeCoeff
end OriginalSingleCurveHZeroInput
end HigherReconstruction.FiniteQuotient.Recognition
end
