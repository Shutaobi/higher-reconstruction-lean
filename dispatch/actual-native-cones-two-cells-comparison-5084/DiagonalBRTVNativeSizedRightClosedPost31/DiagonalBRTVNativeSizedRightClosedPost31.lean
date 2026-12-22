import HigherReconstruction.DiagonalBRTVNativeSizedRightLeibniz31

/-! Strict postcomposition in the native-sized enriched right-module
Hom is the declared actual natural map on each homogeneous slot. -/
noncomputable section
namespace HigherReconstruction.DiagonalNativeSizedRight31
open DiagonalRight
universe u v
variable {k : Type u} [CommRing k] {S : Source.{u,v,v} k}
variable {M N P : ModuleR S} {r n t : ℤ}

theorem closedPost_at31 (η : Natural N P) (F : (maps M N).X r)
    (U : S.Obj) (e : r+n=t) (x : (M.c U).X n) :
    (times (zero_add r) (closedMap η) F).val U n t ⟨e⟩ x =
      (η.atObj U).app t (F.val U n t ⟨e⟩ x) := by
  rw [times_at (zero_add r) _ _ _ e e] <;> rfl

#print axioms closedPost_at31
end HigherReconstruction.DiagonalNativeSizedRight31
end
