import D5ActualRelativePullbackUnitInclusion
import D5ActualCechPullbackFromAffineUnit

/-! The local marked inclusion read in the actual Čech fixture now follows
from the original global unit section, without any independently supplied
readJ or chosen frame on the inverse chart. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

theorem ofAffineUnit_reads_pulledInclusion
    (η : NativeActualRelativeSectionUnit g T T')
    (h : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection U s))
    (sq : ∀ s : Finset (Fin m), s.Nonempty →
      NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s) aX aY)
    (j : nativeStructureModule X ⟶ T)
    (s : Finset (Fin m)) (hs : s.Nonempty) (r : chartRing (nativeAtlasFiniteIntersection U s)) :
    let W := nativeAtlasFiniteIntersection U s
    (η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom r) =
      ((ofAffineUnit η h sq).pullSection s hs).sections (j.val.app (op W) r) :=
  (η.pulledUnitInclusion_reads j (nativeAtlasFiniteIntersection U s) r).trans
    ((ofAffineUnit_reads η h sq s hs (j.val.app (op (nativeAtlasFiniteIntersection U s)) r)).symm)

#print axioms ofAffineUnit_reads_pulledInclusion
end HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
end
