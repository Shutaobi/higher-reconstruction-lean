import HigherReconstruction.DiagonalBRTVAffineExactThreeColumn31

/-! The sign on the middle column of the totalization cancels both
mixed terms. Verify the actual scalar curvature from the two closed
arrows, then use the constructive affine split contracting homotopy.
No curvature or commutation is an unstated extra hypothesis. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
universe u v
variable {R : Type u} [CommRing R] {A B C : Type v}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]

theorem epRaiseColumns_square_zero31 (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (he : p.comp i = 0) :
    epRaiseColumns31 i p * epRaiseColumns31 i p = 0 := by
  apply LinearMap.ext
  intro x
  change ((0:A),i 0,p (i x.1)) = (0,0,0)
  rw [map_zero i]
  exact Prod.ext rfl (Prod.ext rfl (LinearMap.congr_fun he x.1))

theorem epMiddleSign_mixed_zero31 (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (u : Module.End R A) (v : Module.End R B) (w : Module.End R C)
    (hI : v.comp i = i.comp u) (hP : w.comp p = p.comp v) :
    epRaiseColumns31 i p * epDiagonalColumns31 u (-v) w +
      epDiagonalColumns31 u (-v) w * epRaiseColumns31 i p = 0 := by
  apply LinearMap.ext
  intro x
  have hi : v (i x.1) = i (u x.1) := LinearMap.congr_fun hI x.1
  have hp : w (p x.2.1) = p (v x.2.1) := LinearMap.congr_fun hP x.2.1
  change (0 + u 0, i (u x.1) + (-v) (i x.1), p ((-v) x.2.1) + w (p x.2.1)) = (0,0,0)
  rw [map_zero u, zero_add, LinearMap.neg_apply, hi, add_neg_cancel,
    LinearMap.neg_apply, map_neg, hp, neg_add_cancel]

theorem epDiagonalSignedColumns_square31 (f : R)
    (u : Module.End R A) (v : Module.End R B) (w : Module.End R C)
    (hu : u*u=f•1) (hv : v*v=f•1) (hw : w*w=f•1) :
    epDiagonalColumns31 u (-v) w * epDiagonalColumns31 u (-v) w = f • 1 := by
  apply LinearMap.ext
  intro x
  have h₀ : u (u x.1) = f • x.1 := LinearMap.congr_fun hu x.1
  have h₁ : v (v x.2.1) = f • x.2.1 := LinearMap.congr_fun hv x.2.1
  have h₂ : w (w x.2.2) = f • x.2.2 := LinearMap.congr_fun hw x.2.2
  change (u (u x.1),(-v) ((-v) x.2.1),w (w x.2.2)) = (f • x.1,f • x.2.1,f • x.2.2)
  rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg,h₀,h₁,h₂]

theorem epActualSignedTotalization_curvature31 (f : R) (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (u : Module.End R A) (v : Module.End R B) (w : Module.End R C)
    (he : p.comp i = 0) (hI : v.comp i = i.comp u) (hP : w.comp p = p.comp v)
    (hu : u*u=f•1) (hv : v*v=f•1) (hw : w*w=f•1) :
    let D := epRaiseColumns31 i p + epDiagonalColumns31 u (-v) w
    D*D = f • 1 := by
  let d := epRaiseColumns31 i p
  let t := epDiagonalColumns31 u (-v) w
  change (d+t)*(d+t) = _
  calc
    _ = d*d+(d*t+t*d)+t*t := by noncomm_ring
    _ = _ := by
      have h₀ : d*d=0 := epRaiseColumns_square_zero31 i p he
      have h₁ : d*t+t*d=0 := epMiddleSign_mixed_zero31 i p u v w hI hP
      have h₂ : t*t=f•1 := epDiagonalSignedColumns_square31 f u v w hu hv hw
      rw [h₀,h₁,h₂,zero_add,zero_add]

theorem epActualAffineSignedTotalization_contracts31 [Module.Projective R C]
    (f : R) (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (hi : Function.Injective i) (hp : Function.Surjective p) (he : LinearMap.range i = LinearMap.ker p)
    (u : Module.End R A) (v : Module.End R B) (w : Module.End R C)
    (hI : v.comp i = i.comp u) (hP : w.comp p = p.comp v)
    (hu : u*u=f•1) (hv : v*v=f•1) (hw : w*w=f•1) :
    let D := epRaiseColumns31 i p + epDiagonalColumns31 u (-v) w
    ∃ H : Module.End R (A × B × C), D*H + H*D = 1 := by
  have hpi : p.comp i = 0 := by
    apply LinearMap.ext
    intro x
    change i x ∈ LinearMap.ker p
    rw [← he]
    exact ⟨x,rfl⟩
  exact epAffineExactThreeColumn_contracts31 f i p hi hp he u (-v) w
    (epActualSignedTotalization_curvature31 f i p u v w hpi hI hP hu hv hw)

#print axioms epRaiseColumns_square_zero31
#print axioms epMiddleSign_mixed_zero31
#print axioms epDiagonalSignedColumns_square31
#print axioms epActualSignedTotalization_curvature31
#print axioms epActualAffineSignedTotalization_contracts31
end HigherReconstruction.PointRecovery.Morita.Z2.EPAbsolute31
end
