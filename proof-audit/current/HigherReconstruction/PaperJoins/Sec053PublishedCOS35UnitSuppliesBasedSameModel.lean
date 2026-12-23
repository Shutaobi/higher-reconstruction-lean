import HigherReconstruction.PaperJoins.Sec043OriginalDgFromItsGoodQuotient

set_option autoImplicit false
noncomputable section

namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.HHPrimitive.COS.OneObjectSigns

universe u
variable {k I R : Type u} [Field k] [Ring R] [Algebra k R]

/-- A basis of the enveloping algebra exists: its unit component is not zero.
This uses the actual first-map injectivity, not an assumption on its target. -/
private theorem nontrivialOfPublishedSourceUnit53
    (E : Model k I R) (m : ∀ i, E.m [i] = 0) (U : AlgebraDG k)
    (rho : {p : Words k I →ₗ[k] U.T // Taylor E U.W U.d p})
    (inj : Function.Injective (classes rho.property m (E.g E.u))) : Nontrivial U.T := by
  classical
  rcases subsingleton_or_nontrivial U.T with hs | hn
  · exfalso
    let q := E.g E.u
    let a : {i : I // E.g i = q} := ⟨E.u,rfl⟩
    let B := Finsupp.supportedEquivFinsupp (R:=k) (M:=k) {i : I | E.g i = q}
    let x : Top k E.g q := B.symm (Finsupp.single a (1 : k))
    have nx : x ≠ 0 := by
      intro h
      have e : Finsupp.single a (1 : k) = (0 : {i : I // E.g i = q} →₀ k) :=
        (B.apply_symm_apply _).symm.trans ((congrArg B h).trans (map_zero B))
      have atA := congrArg (fun f : {i : I // E.g i = q} →₀ k => f a) e
      exact (one_ne_zero : (1:k) ≠ 0) (by
        simpa only [Finsupp.single_eq_same, Finsupp.zero_apply] using atA)
    have hz (y : At.H U.W U.d (q+1)) : y = 0 := by
      obtain ⟨z,rfl⟩ := (At.boundaries U.W U.d (q+1)).mkQ_surjective y
      have zero : z = 0 := Subtype.ext (hs.elim _ _)
      rw [zero, map_zero]
    exact nx (inj ((hz _).trans (hz _).symm))
  · exact hn

/-- COS Remark 3.3 and Prop. 3.5 at this very strictly unital source, in the
ordinary unbased Hom sets, supply the based clause of the original §5.3
receiver. The two coordinate choices are mere readouts of the same rho. -/
theorem ordinaryCOSForSameModel_of_publishedUnit53
    (E : Model k I R) (m : ∀ i, E.m [i] = 0)
    (lit : originalCOS35At43 E m) : ordinaryCOSForSameModel43 E m := by
  classical
  obtain ⟨U,rho,adj,mate,uq⟩ := lit
  letI : Nontrivial U.T := nontrivialOfPublishedSourceUnit53 E m U rho (uq _).1
  let BU := HomBasis.choose U
  let e := normalizedRawHomEquivTaylor43 BU E
  let r := e.symm rho
  let a (Y : AlgebraDG k) (B : HomBasis Y) :=
    (adj Y).trans (normalizedRawHomEquivTaylor43 B E).symm
  have read (Y : AlgebraDG k) (B : HomBasis Y)
      (t : {p : Words k I →ₗ[k] Y.T // Taylor E Y.W Y.d p}) (w : List I) :
      B.ev (((normalizedRawHomEquivTaylor43 B E).symm t).val w) = t.val (word w) :=
    (normalizedRawHom_word43 B E _ w).symm.trans
      (congrArg (fun r' : {p : Words k I →ₗ[k] Y.T // Taylor E Y.W Y.d p} =>
        r'.val (word w)) ((normalizedRawHomEquivTaylor43 B E).apply_symm_apply t))
  refine ⟨U,BU,r,a,?_,?_⟩
  · intro Y BY g w
    exact (read Y BY (adj Y g) w).trans ((mate Y g w).trans (congrArg g.alg (read U BU rho w)).symm)
  · intro q
    have h : (fun x => classes (e r).property m q x) = originalOrdinaryRhoH43 E m U BU r q := by
      funext x
      apply congrArg ((At.boundaries U.W U.d (q+1)).mkQ)
      exact Subtype.ext (normalizedRawHom_unaryCycle43 BU E m r q x)
    rw [← h]
    exact (congrArg (fun t : {p : Words k I →ₗ[k] U.T // Taylor E U.W U.d p} =>
      Function.Bijective (classes t.property m q)) (e.apply_symm_apply rho)).mpr (uq q)

#print axioms ordinaryCOSForSameModel_of_publishedUnit53
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
