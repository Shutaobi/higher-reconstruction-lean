import HigherReconstruction.PaperJoins.Sec085Keller410GenuineRelativeRegularModelLift
import HigherReconstruction.PaperJoins.Sec085ActualCanonicalRawTotalizedWorldAndStrictGradedReadEmbedding
import HigherReconstruction.DiagonalBRTVRouteHZeroObjectMatch31

/-! The target is the *same-object* small dg model, not any enhancement
of an equivalent abstract category. Transfer pretriangulatedness and
idempotent completeness of the actual singular-Yoneda table along the
previously constructed comparison, which is identity on object labels. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open CategoryTheory PointRecovery.Morita
open Characteristic.K.HExt.Polar.BRTV
universe u v w x h l
set_option autoImplicit false

theorem actualIdempotentCompleteOfBijectiveHomSurjectiveObj85
    {A : Type w} {B : Type x} [Category.{h} A] [Category.{l} B] (F : A ⥤ B)
    (obj : Function.Surjective F.obj)
    (hom : ∀ (X Y : A), Function.Bijective (fun f : X ⟶ Y => F.map f))
    (kar : GenuineHZeroKaroubian85 B) : GenuineHZeroKaroubian85 A := by
  intro X p hp
  obtain ⟨Z,i,r,h₁,h₂⟩ := kar (F.obj X) (F.map p) (by rw [← F.map_comp, hp])
  obtain ⟨Y,rfl⟩ := obj Z
  obtain ⟨j,hj⟩ := (hom Y X).surjective i
  obtain ⟨t,ht⟩ := (hom X Y).surjective r
  refine ⟨Y,j,t,(hom Y Y).injective ?_,(hom X X).injective ?_⟩
  · simpa only [F.map_comp, F.map_id, hj, ht] using h₁
  · simpa only [F.map_comp, hj, ht] using h₂

/-- Keep the source Table abstract while reading its Hom-linear
equivalence as a plain equivalence. No typeclass search has to unpack
the full raw-totalization category of the chosen physical model. -/
private theorem actualTableEmbeddingBijectiveOnHZero85
    {k : Type u} [Field k] {A B : Type v} {L : Table.{u,u,v} k A} {M : Table.{u,u,v} k B}
    (e : Table.Embedding L M) (X Y : Table.OriginalHZeroObj31 L) :
    Function.Bijective (fun f : X ⟶ Y => e.originalHZeroFunctor31.map f) := by
  change Function.Bijective (fun z : L.Hom X.val Y.val 0 => (e.mapH X.val Y.val) z)
  exact (e.mapH X.val Y.val).toEquiv.bijective

variable {k : Type u} [Field k] {O : Type v} (T : Table.{u,u,v} k O)

/-- Native graded comparison is identity on labels and bijective on
each H⁰ Hom. Thus ordinary KY idempotent completeness need only be
read on the original table. -/
theorem actualSYOldWorldKaroubiFromOriginalHZero85
    (kar : GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 T)) :
    GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 (actualNativeTableOldWorld85 T).enhancement.dg) := by
  let e := actualNativeTableOldWorldReadEmbedding85 T
  refine actualIdempotentCompleteOfBijectiveHomSurjectiveObj85 e.originalHZeroFunctor31 ?_ ?_ kar
  · rintro ⟨X⟩
    exact ⟨⟨X⟩,rfl⟩
  · exact actualTableEmbeddingBijectiveOnHZero85 e

theorem actualSYOldWorldPretriangulatedFromOriginal85 (pre : T.Pretriangulated) :
    (actualNativeTableOldWorld85 T).enhancement.dg.Pretriangulated := by
  let p : (actualNativeTableOldWorld85 T).enhancement.dg.Path T :=
    .right (actualNativeTableOldWorldReadEmbedding85 T).arrow
  exact p.pre.mpr pre

#print axioms actualIdempotentCompleteOfBijectiveHomSurjectiveObj85
#print axioms actualSYOldWorldKaroubiFromOriginalHZero85
#print axioms actualSYOldWorldPretriangulatedFromOriginal85
end HigherReconstruction.PeifferBar.Adjoined
end
