import D5ActualChartLocalFiniteLiftLinear

/-! Restricting the finite lift uses the same root-window lifts
and the original frame's section coefficients. This compares
the two actual restriction paths on every pair of subopens. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v

variable {X : Scheme.{u}} {T M : X.Modules} {U V W : X.Opens}
variable {I : Type v} [Fintype I]

theorem nativeActualChartLocalFiniteLift_natural
    (P : NativeActualChartFreeRetract T U I) (w : I → chartSections U M)
    (hV : V ≤ U) (hW : W ≤ V) (x : chartSections V T) :
    nativeActualSectionsRestriction V W hW M (nativeActualChartLocalFiniteLift P w V hV x) =
      nativeActualChartLocalFiniteLift P w W (hW.trans hV)
        (nativeActualSectionsRestriction V W hW T x) := by
  let c (i : I) := P.inclusion V hV x i
  let v (i : I) : chartSections V M := nativeActualSectionsRestriction U V hV M (w i)
  let j : op V ⟶ op W := (homOfLE hW).op
  let r : chartSections V M →+ chartSections W M := (M.val.presheaf.map j).hom
  simp only [nativeActualChartLocalFiniteLift_apply]
  change r (∑ i : I, c i • v i) =
    ∑ i : I, P.inclusion W (hW.trans hV) (nativeActualSectionsRestriction V W hW T x) i •
      nativeActualSectionsRestriction U W (hW.trans hV) M (w i)
  calc
    _ = ∑ i : I, r (c i • v i) := map_sum r _ _
    _ = _ := Finset.sum_congr rfl (fun i _ => by
      have hsmul : r (c i • v i) = (X.presheaf.map j).hom (c i) • r (v i) :=
        M.val.map_smul j (c i) (v i)
      have hc : (X.presheaf.map j).hom (c i) =
          P.inclusion W (hW.trans hV) (nativeActualSectionsRestriction V W hW T x) i :=
        (P.readInclusion hV hW x i).symm
      have hv : r (v i) = nativeActualSectionsRestriction U W (hW.trans hV) M (w i) :=
        (nativeActualSectionsRestriction_comp_apply U V W hV hW M (w i)).symm
      rw [hsmul, hc, hv])

#print axioms nativeActualChartLocalFiniteLift_natural
end HigherReconstruction.D5ActualAffine
end
