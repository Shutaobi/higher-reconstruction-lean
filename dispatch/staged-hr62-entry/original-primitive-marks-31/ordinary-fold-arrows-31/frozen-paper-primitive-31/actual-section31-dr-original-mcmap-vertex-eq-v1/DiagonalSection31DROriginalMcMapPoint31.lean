import HigherReconstruction.DiagonalSection31DROriginalOnFormsPoint31
import HigherReconstruction.DiagonalSection31DROriginalPolyPointEquiv31
import HigherReconstruction.DiagonalSection31DROriginalHochEvenPointEquiv31
import HigherReconstruction.HRFormsComposed

/-! The morphism at Ω₀ is the actual DR vertex push on the same
completed Taylor series, not a newly chosen simplicial map. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {P : Palette k I} {W : ℕ}

theorem nativeMcMapPoint_eq31 (o : Weight.Labels I) (T : Series P W)
    (hs : Swap T) (hc : Core T o) (u : Left o W k) :
    (mcMap o T hs hc).app 0 (nativePolyPointEquiv31 o W u) =
      nativeHochEvenPointEquiv31 P W (DR.push T hs hc u) := by
  let a : {x : (polyOps k o W).Zero 0 // (polyOps k o W).MC x} :=
    nativePolyPointEquiv31 o W u
  let b : {x : (hochOps P W).Zero 0 // (hochOps P W).MC x} :=
    nativeHochEvenPointEquiv31 P W (DR.push T hs hc u)
  have ha : a.val = (polyOps k o W).pointEquiv.symm (srcUnit (DR.Vectors.initial u)) :=
    nativePolyPointEquiv_val31 o W u
  have hb : b.val = (hochOps P W).pointEquiv.symm
      (tgtUnit (DR.Hochschild.initial (DR.push T hs hc u))) :=
    nativeHochEvenPointEquiv_val31 P W (DR.push T hs hc u)
  have hv : vertexValue T (DR.Vectors.initial u) =
      DR.Hochschild.initial (DR.push T hs hc u) := by
    apply Subtype.ext
    rfl
  apply Subtype.ext
  change onForms o T a.val = b.val
  rw [ha, hb, ← hv]
  exact nativeOnFormsPoint_eq31 o T (DR.Vectors.initial u)

#print axioms nativeMcMapPoint_eq31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
