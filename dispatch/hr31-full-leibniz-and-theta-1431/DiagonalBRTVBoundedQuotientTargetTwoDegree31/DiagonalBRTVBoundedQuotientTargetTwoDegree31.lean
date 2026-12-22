import HigherReconstruction.DiagonalBRTVBoundedQuotientProjectionBoundary31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetZeroStalk31
import HigherReconstruction.DiagonalMoritaCompose

/-!
One actual two-degree test in the existing target. We contract the
incoming map onto zero cycles of the Hom from the projection of a
coherent module to the projection of a subsingleton coherent module.
Composition with a primitive of the actual target unit, not a chosen
cycle representative from a cohomology quotient, gives the boundary
difference. This tests only this target Hom and does not assert a
comparison at the nonzero selected stalks.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open PointRecovery.Morita (Category)
open DiagonalClasses (cycles cls)
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {S : Category.{u,u,u+1} k} (P : Projection R S) {M N : Coh R}

local notation "D₀" => S.dg.hom (P.atModule M) (P.atModule N)

/-- In the actual target's degrees -1 and 0, left composition with a
unit primitive splits the map from degree -1 to zero cycles. -/
theorem incomingSubStalk_target_window31 (hs : Subsingleton N.M) :
    ∃ lift : cycles D₀ 0 →ₗ[k] (D₀).X (-1),
      ∀ z, (D₀).d (-1) (lift z) = z.val := by
  let U := P.atModule M
  let V := P.atModule N
  obtain ⟨h, hh⟩ := subsingletonStalk_target_primitive_exists31 P N hs
  let lift : cycles D₀ 0 →ₗ[k] (D₀).X (-1) :=
    (S.dg.m (a:=U) (b:=V) (c:=V) (add_zero (-1:ℤ)) h).comp (cycles D₀ 0).subtype
  refine ⟨lift, ?_⟩
  intro z
  have hh' : (S.dg.hom V V).d (-1) h = S.dg.id V := hh
  have hz : (S.dg.hom U V).d 0 z.val = 0 := z.property
  have ht : DiagonalWeights.twist (-1)
      (S.dg.m (a:=U) (b:=V) (c:=V) (show (-1:ℤ)+(0+1)=0 by decide)
        h ((S.dg.hom U V).d 0 z.val)) = 0 := by
    rw [hz, map_zero, DiagonalEnriched.twist_zero]
  change (S.dg.hom U V).d (-1)
    (S.dg.m (a:=U) (b:=V) (c:=V) (add_zero (-1:ℤ)) h z.val) = z.val
  calc
    _ = S.dg.m (a:=U) (b:=V) (c:=V) (zero_add (0:ℤ))
        ((S.dg.hom V V).d (-1) h) z.val +
      DiagonalWeights.twist (-1)
        (S.dg.m (a:=U) (b:=V) (c:=V) (show (-1:ℤ)+(0+1)=0 by decide)
          h ((S.dg.hom U V).d 0 z.val)) :=
      S.dg.leibniz (a:=U) (b:=V) (c:=V) (add_zero (-1:ℤ)) h z.val
    _ = z.val := by
      have hu : S.dg.m (a:=U) (b:=V) (c:=V) (zero_add (0:ℤ)) (S.dg.id V) z.val = z.val :=
        (S.dg.unit (a:=U) (b:=V) z.val).1
      rw [hh', ht, hu, add_zero]

/-- Comparison of actual target cycles with the projected ordinary
map into this subsingleton stalk. A single lift works for every
explicit difference, not just equality of their cohomology classes. -/
theorem incomingSubStalk_fromMap_test31 (hs : Subsingleton N.M)
    (f : M.M →ₗ[R] N.M) :
    ∃ lift : cycles D₀ 0 →ₗ[k] (D₀).X (-1),
      (∀ z z', (D₀).d (-1) (lift (z'-z)) = z'.val-z.val) ∧
      (∀ z, cls D₀ 0 z = P.fromMap (M:=M) (N:=N) f) := by
  obtain ⟨lift, hlift⟩ := incomingSubStalk_target_window31 (M:=M) P hs
  refine ⟨lift, (fun z z' => hlift (z'-z)), ?_⟩
  intro z
  have hf : f = 0 := LinearMap.ext (fun _ => @Subsingleton.elim _ hs _ _)
  have hzero : cls D₀ 0 (0 : cycles D₀ 0) = P.fromMap (M:=M) (N:=N) f := by
    simp only [hf, map_zero]
  apply (fromMap_rep_iff_boundary31 P f 0 z hzero).mpr
  refine ⟨lift z, ?_⟩
  change (D₀).d (-1) (lift z) = z.val - (0 : (D₀).X 0)
  exact (hlift z).trans (sub_zero _).symm

#print axioms incomingSubStalk_target_window31
#print axioms incomingSubStalk_fromMap_test31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
