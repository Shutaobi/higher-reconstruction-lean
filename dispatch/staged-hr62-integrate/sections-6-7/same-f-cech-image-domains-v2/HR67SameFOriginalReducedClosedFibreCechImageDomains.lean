import HigherReconstruction.HR67SameFOriginalReducedClosedFibreCechDeltaOne
import HigherReconstruction.HR67SameFOriginalReducedClosedFibreCechIncidenceImages
import HigherReconstruction.HR67SameFOriginalReducedClosedFibreCechImageIso

/-! Identify the literal opens used by the existing signed rows with
the actual image opens of the named old pair and triple schemes.
These are equalities of opens in the one same reduced closed fibre. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalReducedCechPairDomain :
    nativeAtlasFiniteIntersection (nativeSameFOriginalReducedClosedFibreCechOpen f) {a,b} =
      nativeSameFOriginalReducedCechPairImage f a b := by
  let H := nativeSameFOriginalReducedClosedFibreGlued f
  let U := nativeSameFOriginalReducedClosedFibreCechOpen f
  apply SetLike.coe_injective
  change ((({a,b} : Finset (Fin (nativeSameFFiniteAffineSize X))).inf U : H.Opens) : Set H) =
    Set.range (nativeSameFOriginalReducedCechPairToGlued f a b).base
  rw [Finset.inf_insert, Finset.inf_singleton]
  exact (nativeSameFOriginalReducedClosedFibreCech_pairImage f a b).symm

theorem nativeSameFOriginalReducedCechTripleDomain (hab : a < b) (hbc : b < c) :
    nativeAtlasFiniteIntersection (nativeSameFOriginalReducedClosedFibreCechOpen f)
      (originalOrderedTripleSlot a b c hab hbc).val =
        nativeSameFOriginalReducedCechTripleImage f a b c := by
  let H := nativeSameFOriginalReducedClosedFibreGlued f
  let U := nativeSameFOriginalReducedClosedFibreCechOpen f
  apply SetLike.coe_injective
  change ((({a,b,c} : Finset (Fin (nativeSameFFiniteAffineSize X))).inf U : H.Opens) : Set H) =
    Set.range (nativeSameFOriginalReducedCechTripleToGlued f a b c).base
  rw [Finset.inf_insert, Finset.inf_insert, Finset.inf_singleton, ← inf_assoc]
  exact (nativeSameFOriginalReducedClosedFibreCech_tripleImage f a b c).symm

theorem nativeSameFOriginalReducedCechErasedDomains (hab : a < b) (hbc : b < c) :
    let U := nativeSameFOriginalReducedClosedFibreCechOpen f
    let q := originalOrderedTripleSlot a b c hab hbc
    nativeAtlasFiniteIntersection U (q.val.erase a) =
        nativeSameFOriginalReducedCechPairImage f b c ∧
      nativeAtlasFiniteIntersection U (q.val.erase b) =
        nativeSameFOriginalReducedCechPairImage f a c ∧
      nativeAtlasFiniteIntersection U (q.val.erase c) =
        nativeSameFOriginalReducedCechPairImage f a b := by
  let U := nativeSameFOriginalReducedClosedFibreCechOpen f
  let q := originalOrderedTripleSlot a b c hab hbc
  have e := originalOrderedTriple_erase a b c hab hbc
  have h₁ : q.val.erase a = {b,c} := e.1
  have h₂ : q.val.erase b = {a,c} := e.2.1
  have h₃ : q.val.erase c = {a,b} := e.2.2
  exact ⟨(congrArg (nativeAtlasFiniteIntersection U) h₁).trans
    (nativeSameFOriginalReducedCechPairDomain f b c),
    (congrArg (nativeAtlasFiniteIntersection U) h₂).trans
      (nativeSameFOriginalReducedCechPairDomain f a c),
    (congrArg (nativeAtlasFiniteIntersection U) h₃).trans
      (nativeSameFOriginalReducedCechPairDomain f a b)⟩

#print axioms nativeSameFOriginalReducedCechPairDomain
#print axioms nativeSameFOriginalReducedCechTripleDomain
#print axioms nativeSameFOriginalReducedCechErasedDomains
end HigherReconstruction.D5ActualAffine
end
