import D5ActualSameBundleDualSignedCech
import D5ActualCechZeroOriginalEntry

/-! The actual same partner's global endomorphism is determined by
the dual chart operations. Existence and uniqueness are proved in
the true degree-zero kernels, not assumed as a global duality map. -/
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

include Q cover overlapN in
theorem sameActualBundleDualGlobalEnd_existsUnique (f : End T) :
    ∃! g : End N, originalEntry (U := U) (T := N) g =
      P.sameActualBundleDualDegreeEquiv a D 0 (originalEntry (U := U) (T := T) f) := by
  let x := originalEntry (U := U) (T := T) f
  let y := P.sameActualBundleDualDegreeEquiv a D 0 x
  have closeX : P.signedEndDelta a 0 x = 0 := P.originalEntry_closed a f
  have closeY : Q.signedEndDelta a 0 y = 0 := by
    change Q.signedEndDelta a 0 (P.sameActualBundleDualDegreeEquiv a D 0 x) = 0
    rw [P.sameActualBundleDualSignedDelta_commute Q a D 0 x, closeX, map_zero]
  obtain ⟨g, hg⟩ := (Q.originalEntry_exact a cover overlapN y).mp closeY
  exact ⟨g, hg, fun g' hg' => Q.originalEntry_injective a cover overlapN (hg'.trans hg.symm)⟩

def sameActualBundleDualGlobalEnd (f : End T) : End N :=
  (P.sameActualBundleDualGlobalEnd_existsUnique Q a D cover overlapN f).exists.choose

theorem sameActualBundleDualGlobalEnd_reads (f : End T) :
    originalEntry (U := U) (T := N) (P.sameActualBundleDualGlobalEnd Q a D cover overlapN f) =
      P.sameActualBundleDualDegreeEquiv a D 0 (originalEntry (U := U) (T := T) f) :=
  (P.sameActualBundleDualGlobalEnd_existsUnique Q a D cover overlapN f).exists.choose_spec

theorem sameActualBundleDualGlobalEnd_bijective
    (overlapT : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t)) :
    Function.Bijective (P.sameActualBundleDualGlobalEnd Q a D cover overlapN) := by
  let e := P.sameActualBundleDualDegreeEquiv a D 0
  constructor
  · intro f f' h
    apply P.originalEntry_injective a cover overlapT
    apply e.injective
    exact (P.sameActualBundleDualGlobalEnd_reads Q a D cover overlapN f).symm.trans
      ((congrArg (originalEntry (U := U) (T := N)) h).trans
        (P.sameActualBundleDualGlobalEnd_reads Q a D cover overlapN f'))
  · intro g
    let y := originalEntry (U := U) (T := N) g
    let x := e.symm y
    have closeY : Q.signedEndDelta a 0 y = 0 := Q.originalEntry_closed a g
    have closeX : P.signedEndDelta a 0 x = 0 := by
      apply (P.sameActualBundleDualDegreeEquiv a D 1).injective
      calc
        _ = Q.signedEndDelta a 0 (e x) := (P.sameActualBundleDualSignedDelta_commute Q a D 0 x).symm
        _ = 0 := by rw [show e x = y from e.apply_symm_apply y, closeY]
        _ = _ := (map_zero (P.sameActualBundleDualDegreeEquiv a D 1)).symm
    obtain ⟨f, hf⟩ := (P.originalEntry_exact a cover overlapT x).mp closeX
    refine ⟨f, Q.originalEntry_injective a cover overlapN ?_⟩
    exact (P.sameActualBundleDualGlobalEnd_reads Q a D cover overlapN f).trans
      ((congrArg e hf).trans (e.apply_symm_apply y))

#print axioms sameActualBundleDualGlobalEnd_existsUnique
#print axioms sameActualBundleDualGlobalEnd_reads
#print axioms sameActualBundleDualGlobalEnd_bijective
end HigherReconstruction.D5ActualAffine.NativeActualCechLocalizedFaces
end
