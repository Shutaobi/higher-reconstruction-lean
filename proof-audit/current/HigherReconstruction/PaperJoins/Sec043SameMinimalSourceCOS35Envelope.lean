import HigherReconstruction.PaperJoins.Sec053OriginalOneObjectCOSAdjunction

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.HHBarMap
open HigherReconstruction.HHBarMap.DGSide

universe u

/-- One-source reading of COS Remark 3.3 and Proposition 3.5. The named
literature unit is rho; the Hom bijection must restrict along this very
rho on every word. No target comparison, H⁰ marking, second envelope,
or claim about an arbitrary adjoint is supplied. -/
theorem hasEnvelope_of_COS35_sameModel43
    {k I R : Type u} [Field k] [Ring R] [Algebra k R]
    (E : Model k I R) (m : ∀ i, E.m [i] = 0) (U : AlgebraDG k)
    (rho : {p : Words k I →ₗ[k] U.T // Taylor E U.W U.d p})
    (adj : ∀ Y : AlgebraDG k, StrictDG U.W U.d Y.W Y.d ≃
      {p : Words k I →ₗ[k] Y.T // Taylor E Y.W Y.d p})
    (mate : ∀ (Y : AlgebraDG k) (g : StrictDG U.W U.d Y.W Y.d) (w : List I),
      (adj Y g).val (word w) = g.alg (rho.val (word w)))
    (unitQuasi : ∀ q : ℤ, Function.Bijective (classes rho.property m q)) :
    HasEnvelope E m := by
  have idUnit : adj U (StrictDG.ident U.W U.d) = rho := by
    apply Subtype.ext
    apply HHBarMap.ext_word
    intro w
    exact mate U (StrictDG.ident U.W U.d) w
  apply hasEnvelope_of_oneObjectAdjunction E m U adj
  · intro X Y l g w
    exact (mate Y (l.thenMap g) w).trans (congrArg g.alg (mate X l w).symm)
  · intro q
    exact (congrArg (fun r : {p : Words k I →ₗ[k] U.T // Taylor E U.W U.d p} =>
      Function.Bijective (classes r.property m q)) idUnit).mpr (unitQuasi q)

#print axioms hasEnvelope_of_COS35_sameModel43
end HigherReconstruction.HHPrimitive.COS
end
