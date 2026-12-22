import HigherReconstruction.PeifferBoothNativeRightChainCut31
import HigherReconstruction.PeifferBoothNativeRightCochainCohClass31

/-! The same strict native chain map acts on the same cut cohomology
classes. The projected representative is natural by right-linearity
at the actual idempotent e. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
open MulOpposite
universe u

variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  (C : Corner T G) {D E : NativeRightCochain31 (Module.End T G)}
  (f : NativeRightChain31 D E)

theorem nativeRightChain_map_closed31 (n : ℤ) (x : D.X n) (hx : D.d n x = 0) :
    E.d n (f.app n x) = 0 := by
  rw [f.comm, hx, map_zero]

theorem nativeRightChainCut_projectRep_natural31 (n : ℤ) (x : D.X n) :
    (C.nativeRightChainCut31 f).app n (C.nativeRightCochainCutProjectRep31 D n x) =
      C.nativeRightCochainCutProjectRep31 E n (f.app n x) := by
  apply Subtype.ext
  exact (C.nativeRightChainCut_app_val31 f n (C.nativeRightCochainCutProjectRep31 D n x)).trans
    (map_smul (f.app n) (op C.e) x)

theorem nativeRightChainCut_fixed_onH_cls31 (n : ℤ) (x : C.NativeRightCut31 (D.X n))
    (hx : (C.nativeRightCochainCut31 D).d n x = 0) :
    DiagonalClasses.onH (C.nativeRightChainCut31 f) n
        (DiagonalClasses.cls (C.nativeRightCochainCut31 D) n ⟨x, hx⟩) =
      DiagonalClasses.cls (C.nativeRightCochainCut31 E) n
        ⟨(C.nativeRightChainCut31 f).app n x, by
          change (C.nativeRightCochainCut31 E).d n
            ((C.nativeRightChainCut31 f).app n x) = 0
          rw [(C.nativeRightChainCut31 f).comm, hx, map_zero]⟩ :=
  DiagonalClasses.onH_cls (C.nativeRightChainCut31 f) ⟨x, hx⟩

theorem nativeRightChainCut_projected_onH_cls31 (n : ℤ) (x : D.X n) (hx : D.d n x = 0) :
    DiagonalClasses.onH (C.nativeRightChainCut31 f) n
        (DiagonalClasses.cls (C.nativeRightCochainCut31 D) n
          ⟨C.nativeRightCochainCutProjectRep31 D n x,
            C.nativeRightCochainCut_projectRep_cycle31 D n x hx⟩) =
      DiagonalClasses.cls (C.nativeRightCochainCut31 E) n
        ⟨C.nativeRightCochainCutProjectRep31 E n (f.app n x),
          C.nativeRightCochainCut_projectRep_cycle31 E n (f.app n x)
            (nativeRightChain_map_closed31 f n x hx)⟩ := by
  refine (C.nativeRightChainCut_fixed_onH_cls31 f n
    (C.nativeRightCochainCutProjectRep31 D n x)
    (C.nativeRightCochainCut_projectRep_cycle31 D n x hx)).trans ?_
  apply congrArg (DiagonalClasses.cls (C.nativeRightCochainCut31 E) n)
  exact Subtype.ext (C.nativeRightChainCut_projectRep_natural31 f n x)

#print axioms nativeRightChain_map_closed31
#print axioms nativeRightChainCut_projectRep_natural31
#print axioms nativeRightChainCut_fixed_onH_cls31
#print axioms nativeRightChainCut_projected_onH_cls31
end HigherReconstruction.FiniteQuotient.Corner
