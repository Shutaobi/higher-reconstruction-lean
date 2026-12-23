import HigherReconstruction.JCRaw
import HigherReconstruction.GZLiteralFullPresentation
import HigherReconstruction.HHPeriodLiteralSquare
import HigherReconstruction.PaperJoins.Sec078OriginalBoothStableRepresentativeNonfree

/- Corollary 7.8, infinite branch.  The source generator is the one in the chosen
perfect enhancement of the literal derived quotient.  Neither a singularity
category equivalence nor a path of quotient models is assumed. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve

open HHPrimitive COS HHBarMap.DGSide Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition
open PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open IsLocalRing ResidueDual.Series
attribute [local instance] neActual
universe v

section SameEnd
variable {k : Type} [Field k] {O V : Type v}
    {C : Cat.{0} O} {D : Cat.{0} V} [Cat.Enriched k C] [Cat.Enriched k D]
    {A : Cat.DG k C} {L : Cat.DG k D} {f : O → V} {F : Cat.Functor C D f}
    {B : AlgebraDG k} {Q : O}

/-- The marked original comparison is the composite out of B itself.
The square in every degree is naturality, not an extension of the comparison
bijection to positive degrees. Both the target and its identification are literal. -/
private def literalPresentation78 (s : Cat.DG.Strict A L F)
    (j : Edge B (A.endDG Q)) (gen : C.Generator Q)
    (h : ∀ n : ℤ, n ≤ 0 → Function.Bijective ((j.f.thenMap (s.endMap Q)).onH n)) :
    Cat.DG.Presentation
      (⟨j.f.thenMap (s.endMap Q),h⟩ : Booth B (L.endDG (f Q))) A L F Q (f Q) where
  generator := gen
  arrow := s
  iso := Cat.Iso.refl D (f Q)
  source := (Zigzag.nil B).fwd j
  target := Zigzag.nil _
  square n x := by
    simp only [Cat.DG.Presentation.refl_transport, Zigzag.equiv_fwd, Zigzag.equiv_nil,
      LinearEquiv.trans_apply, LinearEquiv.refl_apply, Edge.equiv_apply]
    apply Subtype.ext
    change F.map (A.cohom Q Q n (j.f.onH n x)).val =
      (L.cohom (f Q) (f Q) n ((j.f.thenMap (s.endMap Q)).onH n x)).val
    rw [StrictDG.thenMap_H, s.endMap_H]
    exact s.square Q Q n (j.f.onH n x)
end SameEnd

variable {k R U M N : Type} [Field k] [CharZero k]
    [CommRing R] [CommRing U] [Algebra k R] [Algebra k U]
    [IsLocalRing R] [IsLocalRing U] [IsNoetherianRing R] [IsNoetherianRing U]
    [IsAdicComplete (maximalIdeal R) R] [IsAdicComplete (maximalIdeal U) U]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module U N]
    [Module k M] [Module k N] [IsScalarTower k R M] [IsScalarTower k U N]
    [Module.Finite R M] [Module.Finite U N]
    [Nontrivial M] [Nontrivial N] [IsEmpty (Corner R M)] [IsEmpty (Corner U N)]

set_option maxRecDepth 7500 in
set_option maxHeartbeats 1600000 in
/-- Common ordinary BW algebra and the two distinct, original marked VdB inputs
suffice. Return the equivalence of the *two closed-point enhanced categories*.
In particular there is no second Listed or assumption that the output zigzag lifts φ. -/
theorem originalListedClosedFromLiteralSigma78
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (r : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
    (u : Function.Surjective (algebraMap k (U ⧸ maximalIdeal U)))
    (pR : HasLiteralPresentation M r) (pU : HasLiteralPresentation N u)
    (φ : Stable R M ≃ₐ[k] Stable U N) (listed : Single.Listed k (Stable R M))
    (K : Cat.Perfect.{0,v} k) (L L' : Cat.World.{0,v} k)
    {f : (K.perf (full ((C R M).data k))).O → L.O} {f' : (K.perf (full ((C U N).data k))).O → L'.O}
    {F : Cat.Functor (K.perf (full ((C R M).data k))).G L.G f} {F' : Cat.Functor (K.perf (full ((C U N).data k))).G L'.G f'}
    (Q : (K.perf (full ((C R M).data k))).O) (Q' : (K.perf (full ((C U N).data k))).O)
    (sigR : Cat.DG.Strict (K.perf (full ((C R M).data k))).B L.B F) (sigU : Cat.DG.Strict (K.perf (full ((C U N).data k))).B L'.B F')
    (jR : Edge (full ((C R M).data k)) ((K.perf (full ((C R M).data k))).B.endDG Q)) (jU : Edge (full ((C U N).data k)) ((K.perf (full ((C U N).data k))).B.endDG Q'))
    (genR : (K.perf (full ((C R M).data k))).G.Generator Q) (genU : (K.perf (full ((C U N).data k))).G.Generator Q')
    (hR : ∀ n : ℤ, n ≤ 0 → Function.Bijective ((jR.f.thenMap (sigR.endMap Q)).onH n))
    (hU : ∀ n : ℤ, n ≤ 0 → Function.Bijective ((jU.f.thenMap (sigU.endMap Q')).onH n))
    (periodR : L.G.Iso (f Q) (f Q) (-2)) (periodU : L'.G.Iso (f' Q') (f' Q') (-2))
    (ur : (K.model (full ((C R M).data k))).Target L.B (f Q)) (uu : (K.model (full ((C U N).data k))).Target L'.B (f' Q'))
    {ρ : Cat.Rep k R L.O} {ρ' : Cat.Rep k U L'.O} {κ : L.O} {κ' : L'.O}
    (g : ρ.Geometry L.G κ) (g' : ρ'.Geometry L'.G κ') :
    Nonempty (Cat.Path (L.B.full (L.G.thickOf κ)).world
      (L'.B.full (L'.G.thickOf κ')).world) := by
  letI := residueFinite r
  letI := residueFinite u
  obtain ⟨z,hz⟩ := nonisolated φ ch nul r u listed (pR.full r) (pU.full u)
  obtain ⟨w,_hw⟩ := hz
  obtain ⟨p,hp⟩ := K.along w
  let tr := literalPresentation78 sigR jR genR hR
  let tu := literalPresentation78 sigU jU genU hU
  obtain ⟨ω⟩ := L.B.period_of_iso periodR
  obtain ⟨ω'⟩ := L'.B.period_of_iso periodU
  have nr := originalBoothStableRepresentativeNonfree78 (R:=R) (M:=M)
    L.B ρ g.stable (f Q) (S := L.B.endDG (f Q))
    ⟨jR.f.thenMap (sigR.endMap Q),hR⟩ tr.target
  have nu := originalBoothStableRepresentativeNonfree78 (R:=U) (M:=N)
    L'.B ρ' g'.stable (f' Q') (S := L'.B.endDG (f' Q'))
    ⟨jU.f.thenMap (sigU.endMap Q'),hU⟩ tu.target
  exact (Cat.DG.Model.supported tr tu ω ω' ur uu p hp g g' nr nu).2.2

#print axioms originalListedClosedFromLiteralSigma78
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve
end
