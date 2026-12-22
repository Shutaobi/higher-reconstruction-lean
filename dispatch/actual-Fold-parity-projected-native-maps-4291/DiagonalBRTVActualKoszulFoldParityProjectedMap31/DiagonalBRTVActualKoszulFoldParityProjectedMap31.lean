import HigherReconstruction.DiagonalBRTVNativeKoszulFoldFiniteMF31

/-! An arbitrary linear map on the same Fold carriers, cut down by the
actual parity images. Composition is read only when the intermediate
whole map has the correct component parity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} {A B C : KoszulBounded31 F}

def foldParityProjectedMap31 (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B) (p q : ℤ) :
    foldParityRange31 A p →ₗ[P k I] foldParityRange31 B q :=
  ((foldParityRangeProject31 B q).comp f).domRestrict _

theorem foldParityProjection_fixed31 (p : ℤ) (x : foldParityRange31 A p) :
    foldParityProject31 A p x.val = x.val :=
  congrArg Subtype.val (LinearMap.congr_fun (foldParityRange_retract31 A p) x)

theorem foldParityProjectedMap_val31 (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B)
    (p q : ℤ) (h : (foldParityProject31 B q).comp f = f.comp (foldParityProject31 A p))
    (x : foldParityRange31 A p) :
    (foldParityProjectedMap31 f p q x).val = f x.val := by
  change foldParityProject31 B q (f x.val) = f x.val
  have hh := LinearMap.congr_fun h x.val
  change foldParityProject31 B q (f x.val) = f (foldParityProject31 A p x.val) at hh
  rw [foldParityProjection_fixed31 p x] at hh
  exact hh

theorem foldParityProjectedMap_comp31
    (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B)
    (g : foldTotalCarrier31 B →ₗ[P k I] foldTotalCarrier31 C) (p q t : ℤ)
    (h : (foldParityProject31 B q).comp f = f.comp (foldParityProject31 A p)) :
    foldParityProjectedMap31 (g.comp f) p t =
      (foldParityProjectedMap31 g q t).comp (foldParityProjectedMap31 f p q) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change foldParityProject31 C t (g (f x.val)) =
    foldParityProject31 C t (g (foldParityProjectedMap31 f p q x).val)
  rw [foldParityProjectedMap_val31 f p q h x]

theorem foldParityProjectedMap_add31
    (f g : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B) (p q : ℤ) :
    foldParityProjectedMap31 (f+g) p q =
      foldParityProjectedMap31 f p q + foldParityProjectedMap31 g p q := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact map_add (foldParityProject31 B q) (f x.val) (g x.val)

theorem foldParityProjectedMap_sub31
    (f g : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B) (p q : ℤ) :
    foldParityProjectedMap31 (f-g) p q =
      foldParityProjectedMap31 f p q - foldParityProjectedMap31 g p q := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact map_sub (foldParityProject31 B q) (f x.val) (g x.val)

theorem foldParityProjectedMap_id31 (p : ℤ) :
    foldParityProjectedMap31 (LinearMap.id : Module.End (P k I) (foldTotalCarrier31 A)) p p =
      LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (foldParityProjection_fixed31 p x)

theorem foldParityProjectedMap_D31 (p q : ℤ) (e : q%2=(p+1)%2) :
    foldParityProjectedMap31 (foldTotalCurved31 A) p q = foldParityRangeD31 A p q e :=
  LinearMap.ext fun x => Subtype.ext
    (foldParityProjectedMap_val31 (foldTotalCurved31 A) p q (foldParityProject_curved31 A p q e) x)

theorem foldParityProjectedMap_strict31 (f : A ⟶ B) (p : ℤ) :
    foldParityProjectedMap31 (foldTotalMap31 f) p p = foldParityRangeMap31 f p :=
  LinearMap.ext fun x => Subtype.ext
    (foldParityProjectedMap_val31 (foldTotalMap31 f) p p (foldParityProject_map31 f p) x)

#print axioms foldParityProjectedMap_comp31
#print axioms foldParityProjectedMap_add31
#print axioms foldParityProjectedMap_sub31
#print axioms foldParityProjectedMap_id31
#print axioms foldParityProjectedMap_D31
#print axioms foldParityProjectedMap_strict31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
