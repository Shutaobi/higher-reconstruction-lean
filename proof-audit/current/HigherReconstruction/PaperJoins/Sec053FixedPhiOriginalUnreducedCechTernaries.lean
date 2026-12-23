import HigherReconstruction.PaperJoins.Sec053FixedPhiOriginalTernaries
import HigherReconstruction.PaperJoins.Sec053OriginalUnreducedFullDualOrdinaryHH

/-! The prescribed map on the two original ordinary algebras, with the full algebraic
unreduced Cech dual as the actual ordinary Hochschild coefficient at both ends. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
universe u

open CechSupport CechSupport.Lift.OriginalReductionPC

/-- The map is the identity on the ordinary algebra and the true residue
map on coefficients, not a finite or continuous duality. -/
def originalCechHHMark53 {k R M D : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    (P : Parameter k (Stable R M) D)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) P) (n : ℤ) :
    letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
    let j := omegaOnUnreducedCech51 AlgEquiv.refl P l
    letI := FullDualHH.centreRead53 (Subring.center D) j
    letI := FullDualHH.centreComm53 (Subring.center D) j
    FixedPhi.Ordinary.HH P.actions n ≃ FixedPhi.Ordinary.HH (FullDualHH.actionsRead53 P.actions j) n := by
  letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
  let j := omegaOnUnreducedCech51 AlgEquiv.refl P l
  letI := FullDualHH.centreRead53 (Subring.center D) j
  letI := FullDualHH.centreComm53 (Subring.center D) j
  exact FixedPhi.Ordinary.transportEquiv (FullDualHH.changeRead53 P.actions j) n

private theorem actualImageInTwoMarkings53 {X X' Y Y' : Type*}
    (a : X ≃ X') (b : Y ≃ Y') (e : X ≃ Y) (U : Set X) (V : Set Y) :
    e '' U = V ↔ ((a.symm.trans e).trans b) '' (a '' U) = b '' V := by
  have h : ((a.symm.trans e).trans b) '' (a '' U) = b '' (e '' U) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨e x,⟨x,hx,rfl⟩,by simp⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨a x,⟨x,hx,rfl⟩,by simp⟩
  rw [h]
  constructor
  · exact fun he => congrArg (Set.image b) he
  · intro he
    ext y
    constructor
    · intro hy
      have hb : b y ∈ b '' (e '' U) := ⟨y,hy,rfl⟩
      rw [he] at hb
      obtain ⟨v,hv,eq⟩ := hb
      exact b.injective eq ▸ hv
    · intro hy
      have hb : b y ∈ b '' V := ⟨y,hy,rfl⟩
      rw [← he] at hb
      obtain ⟨v,hv,eq⟩ := hb
      exact b.injective eq ▸ hv

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]


open HHBarMap HHBarMap.DGSide MinimalIngress Periodic

variable {R' N : Type u} [CommRing R'] [Algebra k R'] [IsLocalRing R']
    [IsNoetherianRing R'] [IsDomain R'] [AddCommGroup N] [Module R' N]
    [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]



set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem paperFixedPhiOriginalUnreducedCechTernaries53
    (φ : Stable R M ≃ₐ[k] Stable R' N)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iwA : OnLengths R k (Module.End R (R × M)) A.hull.E)
    (iwB : OnLengths R' k (Module.End R' (R' × N)) B.hull.E)
    (roots : Block.RootCondition k)
    (FA : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k)))
    (FB : letI := B.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R' N).data k)))
    (bclA : letI := A.active; NCCR.Restriction (presentation ((C R M).data k)) ((C R M).read k))
    (bclB : letI := B.active; NCCR.Restriction (presentation ((C R' N).data k)) ((C R' N).read k))
    (LA LB : AlgebraDG k)
    (boothA : Booth (full ((C R M).data k)) LA) (perA : PeriodUnit LA (-2))
    (boothB : Booth (full ((C R' N).data k)) LB) (perB : PeriodUnit LB (-2))
    (cos : letI := A.active
           ordinaryCOSForSameModel43 (originalPeifferMinimal51 ((C R M).data k) FA) FA.minimal.unary) :
    (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, (actual (T:=R') (M:=N) k).symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
        φ ((actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) x))) ↔
    let jA := originalCechHHMark53 A.pack.chart A.supporting 3
    let jB := originalCechHHMark53 B.pack.chart B.supporting 3
    let theta := (jA.symm.trans (A.pack.chart.phiStar B.pack.chart φ 3)).trans jB
    theta '' (jA '' originalOrdinaryCentralK53 A aAR aLD FA) =
      jB '' originalOrdinaryCentralK53 B bAR bLD FB := by
  let jA := originalCechHHMark53 A.pack.chart A.supporting 3
  let jB := originalCechHHMark53 B.pack.chart B.supporting 3
  exact (paperFixedPhiOriginalTernaries53 A B φ aAR aLD bAR bLD iwA iwB roots FA FB
    bclA bclB LA LB boothA perA boothB perB cos).trans
    (actualImageInTwoMarkings53 jA jB (A.pack.chart.phiStar B.pack.chart φ 3) _ _)

#print axioms originalCechHHMark53
#print axioms paperFixedPhiOriginalUnreducedCechTernaries53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
