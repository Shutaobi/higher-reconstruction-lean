import HigherReconstruction.PeifferOrbitReindex
import HigherReconstruction.PaperJoins.Sec053FixedPhiOnActualFreeColumnBoothSites
import HigherReconstruction.PaperJoins.Sec051ActualStableMarkToLiteralH0CechAndDual

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry ResidueDual
open CechSupport CechSupport.Lift.OriginalReductionPC CentreAtMCM
attribute [local instance] cechKModule51
universe u v v'

/-- A commuting square of prescribed maps gives exactly the same condition on sets.
No identification of the carriers at the corners is used. -/
theorem actualMarkedImageIff53 {A B A' B' : Type*} (a : A ≃ A') (b : B ≃ B')
    (s : A ≃ B) (t : A' ≃ B') (e : ∀ x, t (a x) = b (s x))
    (X : Set A) (Y : Set B) : t '' (a '' X) = b '' Y ↔ s '' X = Y := by
  have h : t '' (a '' X) = b '' (s '' X) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => e x
  rw [h]
  exact (Set.image_injective.mpr b.injective).eq_iff

section Chart
variable {k A B A' B' D E : Type u} [Field k]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B']
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E]
    [IsLocalRing (O k)] (F : Parameter k A D) (G : Parameter k B E)
    (a : A ≃ₐ[k] A') (b : B ≃ₐ[k] B') (p : A' ≃ₐ[k] B')

/-- Ordinary Hochschild transport for the *literal* p, not a choice of a stable phi
carrying the line. The commuting square is proved on every class before images.
U,V can be the unreduced Cech dual models. -/
theorem literalMarkedParameterSquare53 (n : ℤ)
    {U : Type v} {V : Type v'}
    (u : FixedPhi.Ordinary.HH (F.reindex a).actions n ≃ U)
    (v : FixedPhi.Ordinary.HH (G.reindex b).actions n ≃ V)
    (X : Set (FixedPhi.Ordinary.HH F.actions n))
    (Y : Set (FixedPhi.Ordinary.HH G.actions n)) :
    let ma := (F.phiStar (F.reindex a) a n).trans u
    let mb := (G.phiStar (G.reindex b) b n).trans v
    let t := (u.symm.trans ((F.reindex a).phiStar (G.reindex b) p n)).trans v
    t '' (ma '' X) = mb '' Y ↔ F.phiStar G ((a.trans p).trans b.symm) n '' X = Y := by
  let s := (a.trans p).trans b.symm
  have sb : s.trans b = a.trans p := by
    ext x
    change b (b.symm (p (a x))) = p (a x)
    exact b.apply_symm_apply _
  apply actualMarkedImageIff53
  intro x
  change v (((F.reindex a).phiStar (G.reindex b) p n)
    (u.symm (u ((F.phiStar (F.reindex a) a n) x)))) =
    v ((G.phiStar (G.reindex b) b n) ((F.phiStar G s n) x))
  rw [u.symm_apply_apply]
  exact congrArg v <| calc
    _ = (F.phiStar (G.reindex b) (a.trans p) n) x :=
      (F.phiStar_trans (F.reindex a) (G.reindex b) a p n x).symm
    _ = (F.phiStar (G.reindex b) (s.trans b) n) x :=
      congrArg (fun m => (F.phiStar (G.reindex b) m n) x) sb.symm
    _ = _ := F.phiStar_trans G (G.reindex b) s b n x
end Chart

section Literal
variable {k R M D : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    (F : Parameter k (Stable R M) D)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) F)

/-- On the original quotient algebra, take its own words and transfer coefficients
by the *specified* original beta on algebraic unreduced Cech fractions. -/
def literalOriginalCechHHMark53 (n : ℤ) :=
  let a := actual (T:=R) (M:=M) k
  let j := (omegaOnUnreducedCech51 AlgEquiv.refl F l).trans
    (originalStableToH0Dual51 (R:=R) (M:=M) k l.t)
  letI := FullDualHH.centreRead53 (Subring.center D) j
  letI := FullDualHH.centreComm53 (Subring.center D) j
  FixedPhi.Ordinary.transportEquiv (FullDualHH.changeRead53 (F.reindex a).actions j) n
end Literal

#print axioms literalMarkedParameterSquare53
#print axioms literalOriginalCechHHMark53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
