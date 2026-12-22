import HigherReconstruction.DiagonalBRTVLiteralBlockCokerMaps31

/-! Quotient descent for the already-present signed two-block map.
This handles only the raw quotient; the original Factor Coker and its
specific closing map are attached separately through their checked
conjugacy, so no literal cone instance is unfolded in this proof. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.BlockCoker31
universe u
variable {R U V X Y W : Type u} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup W] [Module R W]
variable (a : U →ₗ[R] V) (c : X →ₗ[R] Y) (b : X →ₗ[R] V) (J : Submodule R Y)
local notation "B₁" => block31 a (-c) b

def blockPushoutRawAdd31
    (u : (V ⧸ LinearMap.range a) →ₗ[R] W) (v : (Y ⧸ J) →ₗ[R] W) :
    (V × Y) →ₗ[R] W :=
  (u.comp ((LinearMap.range a).mkQ.comp (LinearMap.fst R V Y))) +
    (v.comp (J.mkQ.comp (LinearMap.snd R V Y)))

theorem blockPushoutRawKer31
    (u : (V ⧸ LinearMap.range a) →ₗ[R] W) (v : (Y ⧸ J) →ₗ[R] W)
    (sq : ∀ x : X, u ((LinearMap.range a).mkQ (b x)) = v (J.mkQ (c x))) :
    LinearMap.range (B₁) ≤ LinearMap.ker (blockPushoutRawAdd31 a J u v) := by
  rintro w ⟨⟨y,x⟩,rfl⟩
  let q := (LinearMap.range a).mkQ
  have ha : q (a y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,rfl⟩
  change u (q (a y+b x)) + v (J.mkQ ((-c) x)) = 0
  rw [map_add,ha,zero_add,LinearMap.neg_apply,map_neg,map_neg,sq x,add_neg_cancel]

theorem blockCokerIsPushoutOnBlock31
    (u : (V ⧸ LinearMap.range a) →ₗ[R] W) (v : (Y ⧸ J) →ₗ[R] W)
    (right : (Y ⧸ J) →ₗ[R] ((V × Y) ⧸ LinearMap.range (B₁)))
    (right_mk : ∀ x : Y, right (J.mkQ x) = (LinearMap.range (B₁)).mkQ (0,x))
    (sq : ∀ x : X, u ((LinearMap.range a).mkQ (b x)) = v (J.mkQ (c x))) :
    ∃! w : ((V × Y) ⧸ LinearMap.range (B₁)) →ₗ[R] W,
      (∀ x, w (incl31 a (-c) b x) = u x) ∧ (∀ y, w (right y) = v y) := by
  let qV := (LinearMap.range a).mkQ
  let qB := (LinearMap.range (B₁)).mkQ
  let w := (LinearMap.range (B₁)).liftQ (blockPushoutRawAdd31 a J u v)
    (blockPushoutRawKer31 a c b J u v sq)
  have wV (x : V ⧸ LinearMap.range a) : w (incl31 a (-c) b x) = u x := by
    obtain ⟨y,rfl⟩ := (LinearMap.range a).mkQ_surjective x
    rw [incl_mk31]
    change u (qV y) + v (J.mkQ 0) = u (qV y)
    rw [map_zero,map_zero,add_zero]
  have wY (x : Y ⧸ J) : w (right x) = v x := by
    obtain ⟨y,rfl⟩ := J.mkQ_surjective x
    rw [right_mk]
    change u (qV 0) + v (J.mkQ y) = v (J.mkQ y)
    rw [map_zero,map_zero,zero_add]
  refine ⟨w,⟨wV,wY⟩,?_⟩
  intro w' hw
  apply LinearMap.ext
  intro z
  obtain ⟨⟨y,x⟩,rfl⟩ := (LinearMap.range (B₁)).mkQ_surjective z
  have he : incl31 a (-c) b (qV y) + right (J.mkQ x) = qB (y,x) := by
    rw [incl_mk31,right_mk,← map_add]
    exact congrArg qB (Prod.ext (add_zero y) (zero_add x))
  change w' (qB (y,x)) = w (qB (y,x))
  rw [← he,map_add,map_add,hw.1,hw.2,wV,wY]

#print axioms blockPushoutRawAdd31
#print axioms blockPushoutRawKer31
#print axioms blockCokerIsPushoutOnBlock31
end HigherReconstruction.PointRecovery.Morita.Z2.BlockCoker31
end
