import D5ActualAtlasSelectedFrameTensor

/-! A target frame may be specified by the fact that the restrictions
of the actual source frame vectors form a basis of the actual target
section module. Such a target is forced; no second frame is assumed. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v} [Fintype I] [DecidableEq I]
variable {T : X.Modules} {U W : X.Opens}

theorem nativeActualFreeFrameFaceReads_iff_basis_of_restrictions
    (h : W ≤ U) (F : NativeActualFreeFrame I T U) :
    (∃ G : NativeActualFreeFrame I T W, NativeActualFreeFrameFaceReads h F G) ↔
    ∃ b : Basis I (chartRing W) (chartSections W T), ∀ i,
      nativeActualSectionsRestriction U W h T (nativeActualFreeFrameVector F i) = b i := by
  constructor
  · rintro ⟨G, read⟩
    exact ⟨Basis.ofEquivFun G, fun i => (read i).trans (nativeActualFreeFrame_basisVector G i).symm⟩
  · rintro ⟨b, read⟩
    refine ⟨b.equivFun, ?_⟩
    intro i
    have hb : b i = nativeActualFreeFrameVector b.equivFun i := by
      simpa only [Basis.ofEquivFun_equivFun] using nativeActualFreeFrame_basisVector b.equivFun i
    exact (read i).trans hb

theorem nativeActualFreeFrameFaceReads_target_unique
    (h : W ≤ U) (F : NativeActualFreeFrame I T U)
    (G H : NativeActualFreeFrame I T W)
    (g : NativeActualFreeFrameFaceReads h F G) (k : NativeActualFreeFrameFaceReads h F H) :
    G = H := by
  let R : CommRingCat.{u} := chartRing W
  let std := Basis.ofEquivFun (LinearEquiv.refl R (I → R))
  have same : G.symm = H.symm := by
    apply std.ext'
    intro i
    have b : std i = Pi.single i (1 : R) :=
      congrFun (Basis.coe_ofEquivFun (LinearEquiv.refl R (I → R))) i
    rw [b]
    exact (g i).symm.trans (k i)
  exact congrArg (fun e : (I → R) ≃ₗ[R] chartSections W T => e.symm) same

#print axioms nativeActualFreeFrameFaceReads_iff_basis_of_restrictions
#print axioms nativeActualFreeFrameFaceReads_target_unique
end HigherReconstruction.D5ActualAffine
end
