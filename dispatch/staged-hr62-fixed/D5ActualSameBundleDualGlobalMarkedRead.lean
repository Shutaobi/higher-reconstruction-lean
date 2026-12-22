import D5ActualSameBundleDualGlobalHZero

/-! The originally supplied O projector on the actual partner is the
image of the originally supplied O projector on T. This assertion is
read on every genuine cover slot and glued uniquely; it is not a
choice of a possibly different trivial summand. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T N : X.Modules}
  {B : Type u} [CommRing B]
variable (P : NativeActualCechLocalizedFaces U T) (Q : NativeActualCechLocalizedFaces U N)
  (a : B →+* chartRing (⊤ : X.Opens)) (D : NativeActualDualCechFrame U T N)
  (cover : (⨆ i, U i) = ⊤)
  (overlapN : ∀ s t : Intersection m 0,
    NativeOriginalAtlasOverlapData N (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t))

theorem sameActualBundleDualGlobalEnd_reads_actualZeroSlot (f : End T) (s : Intersection m 0) :
    evalLinear (nativeActualCechZeroOpen U s) N (P.sameActualBundleDualGlobalEnd Q a D cover overlapN f) =
      P.actualFace_dualChartEnd s.val
        (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))
        (D.atFace s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)))
        (MulOpposite.op (evalLinear (nativeActualCechZeroOpen U s) T f)) :=
  congrFun (P.sameActualBundleDualGlobalEnd_reads Q a D cover overlapN f) s

theorem sameActualBundleDualGlobalEnd_preserves_sameOmark
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (j' : nativeStructureModule X ⟶ N) (p' : N ⟶ nativeStructureModule X)
    (hj : ∀ (s : Intersection m 0) (r : X.presheaf.obj (op (nativeActualCechZeroOpen U s))),
      (D.atFace s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)))
        (nativeActualUnitInclusionAtChart (nativeActualCechZeroOpen U s) j' r) =
      (nativeActualUnitProjectionAtChart (nativeActualCechZeroOpen U s) p).dualMap
        ((HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time.dualUnit
          (S := X.presheaf.obj (op (nativeActualCechZeroOpen U s)))).symm r))
    (hp : ∀ (s : Intersection m 0) (x : chartSections (nativeActualCechZeroOpen U s) N),
      nativeActualUnitProjectionAtChart (nativeActualCechZeroOpen U s) p' x =
      (HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time.dualUnit
        (S := X.presheaf.obj (op (nativeActualCechZeroOpen U s))))
        ((nativeActualUnitInclusionAtChart (nativeActualCechZeroOpen U s) j).dualMap
          (D.atFace s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)) x))) :
    P.sameActualBundleDualGlobalEnd Q a D cover overlapN (p ≫ j) = p' ≫ j' := by
  apply Q.originalEntry_injective a cover overlapN
  funext s
  have hs : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)
  letI := P.actualFace_reflexive s.val hs
  exact (P.sameActualBundleDualGlobalEnd_reads_actualZeroSlot Q a D cover overlapN (p ≫ j) s).trans
    (nativeActualDualChartEnd_reads_marked_O (nativeActualCechZeroOpen U s) (D.atFace s.val hs)
      j p j' p' (hj s) (hp s))

#print axioms sameActualBundleDualGlobalEnd_reads_actualZeroSlot
#print axioms sameActualBundleDualGlobalEnd_preserves_sameOmark
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
