import D5ActualChartFreeRetractViaPairedSections

/-! If the original frame has both inverse equations, the derived
middle frame also has both. Merely having a retraction does not
assert freeness on the entire open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v

variable {X : Scheme.{u}} {T M : X.Modules} {A : X.Opens} {I : Type v}
variable (P : NativeActualChartFreeRetract T A I)
variable (e : ∀ V : X.Opens, V ≤ A →
  (chartSections V T × chartSections V T) ≃ₗ[chartRing V] chartSections V M)
variable (fwd : ∀ {V W : X.Opens} (hV : V ≤ A) (hW : W ≤ V)
  (z : chartSections V T × chartSections V T),
    nativeActualSectionsRestriction V W hW M (e V hV z) =
      e W (hW.trans hV) (nativeActualSectionsRestriction V W hW T z.1,
        nativeActualSectionsRestriction V W hW T z.2))
variable (rev : ∀ {V W : X.Opens} (hV : V ≤ A) (hW : W ≤ V) (z : chartSections V M),
    (e W (hW.trans hV)).symm (nativeActualSectionsRestriction V W hW M z) =
      (nativeActualSectionsRestriction V W hW T ((e V hV).symm z).1,
        nativeActualSectionsRestriction V W hW T ((e V hV).symm z).2))

theorem nativeActualChartFreeRetractViaPairedSections_isFree
    (free : ∀ (V : X.Opens) (h : V ≤ A) (x : I → chartRing V),
      P.inclusion V h (P.projection V h x) = x)
    (V : X.Opens) (h : V ≤ A) (x : I ⊕ I → chartRing V) :
    let F := nativeActualChartFreeRetractViaPairedSections P e fwd rev
    F.inclusion V h (F.projection V h x) = x := by
  let E := e V h
  let J := actualFramePairSumIndex (chartRing V) I
  let a := nativeActualChartPairedFrameInclusion P V h
  let b := nativeActualChartPairedFrameProjection P V h
  have hh (z : (I → chartRing V) × (I → chartRing V)) : a (b z) = z :=
    Prod.ext (free V h z.1) (free V h z.2)
  change J (a (E.symm (E (b (J.symm x))))) = x
  calc
    _ = J (a (b (J.symm x))) := congrArg (fun y => J (a y)) (E.symm_apply_apply _)
    _ = J (J.symm x) := congrArg J (hh _)
    _ = x := J.apply_symm_apply _

#print axioms nativeActualChartFreeRetractViaPairedSections_isFree
end HigherReconstruction.D5ActualAffine
end
