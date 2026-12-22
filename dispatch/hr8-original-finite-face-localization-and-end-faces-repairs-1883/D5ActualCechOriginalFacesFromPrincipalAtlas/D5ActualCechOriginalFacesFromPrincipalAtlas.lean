import D5ActualAtlasFiniteFaceJointLocalization
import D5ActualCechEndSectionFaces

/-! The existing original Čech restriction construction can take an
actual affine atlas and pointwise frames of its same T. For each
nonempty indexing set select one genuine chart anchor; the resulting
ring and module maps remain the actual restriction maps on X. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {m : ℕ}

def nativeActualCechLocalizedFaces_of_principalAtlas
    (T : X.Modules) (U : Fin m → X.Opens) (A : Fin m → CommRingCat.{u})
    (j : ∀ k, Spec (A k) ⟶ X) [∀ k, IsOpenImmersion (j k)]
    (sameChart : ∀ k, U k = (j k).opensRange)
    (d : ∀ k, Fin m → A k)
    (principal : ∀ k i, j k ⁻¹ᵁ (U i) = PrimeSpectrum.basicOpen (d k i))
    (pointT : ∀ k, NativeActualTPointwiseSplit T (U k)) :
    NativeActualCechLocalizedFaces U T := by
  classical
  let anchor (s : Finset (Fin m)) (hs : s.Nonempty) : Fin m := hs.choose
  have has (s : Finset (Fin m)) (hs : s.Nonempty) : anchor s hs ∈ s := hs.choose_spec
  let S (s t : Finset (Fin m)) (hs : s.Nonempty) :=
    nativeActualFiniteFaceSubmonoid U s t (has s hs)
      (j (anchor s hs)) (sameChart (anchor s hs)) (d (anchor s hs))
      (fun i _ => principal (anchor s hs) i)
  have face (s t : Finset (Fin m)) (hs : s.Nonempty) (h : s ⊆ t) :
      NativeActualRingLocalizes (nativeAtlasFiniteIntersection U s)
        (nativeAtlasFiniteIntersection U t) (nativeAtlasFiniteIntersection_subset U h) (S s t hs) ∧
      NativeActualModuleLocalizes (nativeAtlasFiniteIntersection U s)
        (nativeAtlasFiniteIntersection U t) (nativeAtlasFiniteIntersection_subset U h) T (S s t hs) :=
    nativeActualFiniteFace_jointLocalization U s t (has s hs) h
      (j (anchor s hs)) (sameChart (anchor s hs)) (d (anchor s hs))
      (fun i _ => principal (anchor s hs) i) T (pointT (anchor s hs))
  have slot := nativeActualAtlasNonemptyFiniteIntersection_T_finiteProjective T U A j sameChart d principal pointT
  exact { denominators := fun {s t} hs _ => S s t hs
          ringLoc := fun {s t} hs h => (face s t hs h).1
          modLoc := fun {s t} hs h => (face s t hs h).2
          fin := fun s hs => (slot s hs).1
          proj := fun s hs => (slot s hs).2 }

#print axioms nativeActualCechLocalizedFaces_of_principalAtlas
end HigherReconstruction.D5ActualAffine
end
