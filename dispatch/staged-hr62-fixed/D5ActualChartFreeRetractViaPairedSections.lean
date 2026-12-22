import D5ActualChartPairedFrameCoordinates

/-! Carry the actual frame to the actual middle sheaf via the
restriction-compatible pair of endpoint sections, on every subopen. -/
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

def nativeActualChartFreeRetractViaPairedSections : NativeActualChartFreeRetract M A (I ⊕ I) where
  inclusion V h :=
    (actualFramePairSumIndex (chartRing V) I).toLinearMap.comp
      ((nativeActualChartPairedFrameInclusion P V h).comp (e V h).symm.toLinearMap)
  projection V h :=
    (e V h).toLinearMap.comp ((nativeActualChartPairedFrameProjection P V h).comp
      (actualFramePairSumIndex (chartRing V) I).symm.toLinearMap)
  split V h x := by
    let E := e V h
    let J := actualFramePairSumIndex (chartRing V) I
    let a := nativeActualChartPairedFrameInclusion P V h
    let b := nativeActualChartPairedFrameProjection P V h
    change E (b (J.symm (J (a (E.symm x))))) = x
    calc
      _ = E (b (a (E.symm x))) := congrArg (fun z => E (b z)) (J.symm_apply_apply _)
      _ = E (E.symm x) := congrArg E (nativeActualChartPairedFrame_split P V h _)
      _ = x := E.apply_symm_apply _
  readInclusion {V W} hV hW x k := by
    have z := rev hV hW x
    cases k with
    | inl i =>
      change P.inclusion W (hW.trans hV)
          ((e W (hW.trans hV)).symm (nativeActualSectionsRestriction V W hW M x)).1 i =
        (X.presheaf.map (homOfLE hW).op).hom (P.inclusion V hV ((e V hV).symm x).1 i)
      rw [congrArg Prod.fst z]
      exact P.readInclusion hV hW ((e V hV).symm x).1 i
    | inr i =>
      change P.inclusion W (hW.trans hV)
          ((e W (hW.trans hV)).symm (nativeActualSectionsRestriction V W hW M x)).2 i =
        (X.presheaf.map (homOfLE hW).op).hom (P.inclusion V hV ((e V hV).symm x).2 i)
      rw [congrArg Prod.snd z]
      exact P.readInclusion hV hW ((e V hV).symm x).2 i
  readProjection {V W} hV hW x := by
    let u := (P.projection V hV (fun i => x (.inl i)), P.projection V hV (fun i => x (.inr i)))
    calc
      _ = e W (hW.trans hV) (nativeActualSectionsRestriction V W hW T u.1,
          nativeActualSectionsRestriction V W hW T u.2) := fwd hV hW u
      _ = _ := congrArg (e W (hW.trans hV))
        (Prod.ext (P.readProjection hV hW (fun i => x (.inl i)))
          (P.readProjection hV hW (fun i => x (.inr i))))

#print axioms nativeActualChartFreeRetractViaPairedSections
end HigherReconstruction.D5ActualAffine
end
