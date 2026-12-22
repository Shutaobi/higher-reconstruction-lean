import D5ActualBundleTransportRecoverOn

/-! Canonical equality of opens transports actual section maps,
and the naturality of two such maps is preserved by transport. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {M N : X.Modules}

def nativeActualSectionLinear_openCongr {W W' : X.Opens} (same : W = W')
    (F : chartSections W M →ₗ[chartRing W] chartSections W N) :
    chartSections W' M →ₗ[chartRing W'] chartSections W' N :=
  same ▸ F

theorem nativeActualSectionLinear_openCongr_natural
    {V W V' W' : X.Opens} (sameV : V = V') (sameW : W = W')
    (h : W ≤ V) (h' : W' ≤ V')
    (F : chartSections V M →ₗ[chartRing V] chartSections V N)
    (G : chartSections W M →ₗ[chartRing W] chartSections W N)
    (read : ∀ x, G (nativeActualSectionsRestriction V W h M x) =
      nativeActualSectionsRestriction V W h N (F x)) (x : chartSections V' M) :
    nativeActualSectionLinear_openCongr sameW G (nativeActualSectionsRestriction V' W' h' M x) =
      nativeActualSectionsRestriction V' W' h' N (nativeActualSectionLinear_openCongr sameV F x) := by
  subst V'
  subst W'
  exact read x

#print axioms nativeActualSectionLinear_openCongr
#print axioms nativeActualSectionLinear_openCongr_natural
end HigherReconstruction.D5ActualAffine
end
