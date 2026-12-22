import HigherReconstruction.DiagonalBRTVNativePerfectPullback31
import HigherReconstruction.DiagonalBRTVCWBoundedTheta

/-! Literal finite/bounded object dictionary for Chen–Keller–Wang–Wang,
Corollary 7.5 and Corollary 9.3. No new complex or quotient is introduced:
one forgets or supplies a witness for the existing bounded interval.
The actual native notion of quasi-isomorphism is already characterized
by `BoundedTheta.quasi_iff_native_cohomology`. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower (Cochain)
universe u
variable {R : Type u} [CommRing R]

theorem nativeBounded_finite_availability31 (C : Cochain.{u,u} R) :
    (∃ A : BoundedCoh R, A.cochain = C) ↔
      (∀ i : ℤ, Module.Finite R (C.X i)) ∧
        ∃ lo hi : ℤ, ∀ i : ℤ, (i < lo ∨ hi < i) → Subsingleton (C.X i) := by
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨A.finiteTerm,A.lower,A.upper,A.outside⟩
  · rintro ⟨h,l,u,b⟩
    exact ⟨⟨C,h,l,u,b⟩,rfl⟩

theorem nativeBounded_projective_availability31 (C : Cochain.{u,u} R) :
    (∃ A : BoundedCoh R, A.cochain = C ∧ NativeBoundedProjective31 A) ↔
      (∀ i : ℤ, Module.Finite R (C.X i) ∧ Module.Projective R (C.X i)) ∧
        ∃ lo hi : ℤ, ∀ i : ℤ, (i < lo ∨ hi < i) → Subsingleton (C.X i) := by
  constructor
  · rintro ⟨A,rfl,hP⟩
    exact ⟨fun i => ⟨A.finiteTerm i,hP i⟩,A.lower,A.upper,A.outside⟩
  · rintro ⟨h,l,u,b⟩
    exact ⟨⟨C,fun i => (h i).1,l,u,b⟩,rfl,fun i => (h i).2⟩

#print axioms nativeBounded_finite_availability31
#print axioms nativeBounded_projective_availability31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
