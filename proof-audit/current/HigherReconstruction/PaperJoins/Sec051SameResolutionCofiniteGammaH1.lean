import HigherReconstruction.PaperJoins.Sec051OriginalJacPowerTorsionAndActualInjectiveLifts

/- Equal radicals identify the actual torsion submodules of every term.
The cohomology map on the SAME complex is literally identity on
underlying cycles; neither Cech transport nor a second resolution is used. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
universe u
variable {Z : Type u} [CommRing Z] [IsNoetherianRing Z]
variable (τ σ : Z)
variable (h : (Ideal.span ({τ} : Set Z)).radical = (Ideal.span ({σ} : Set Z)).radical)
include h

section Term
variable {V : Type u} [AddCommGroup V] [Module Z V]
theorem gammaSameRadicalTermMem51 (x : V) : x ∈ gam τ V ↔ x ∈ gam σ V :=
  (originalJacPowerTorsionIff51 τ (Ideal.span ({τ} : Set Z)).radical rfl x).trans
    (originalJacPowerTorsionIff51 σ (Ideal.span ({τ} : Set Z)).radical h.symm x).symm

theorem gammaSameRadicalTermEq51 : gam τ V = gam σ V := by
  ext x
  exact gammaSameRadicalTermMem51 τ σ h x

def gammaSameRadicalTermMap51 : gam τ V →ₗ[Z] gam σ V where
  toFun x := ⟨x.val,(gammaSameRadicalTermMem51 τ σ h x.val).mp x.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
end Term

section Complex
variable {E F G : Type u}
    [AddCommGroup E] [Module Z E] [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]
    (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
    (h1 : LinearMap.ker g = LinearMap.range f)

def gammaSameRadicalCycleMap51 : Z1 τ g →ₗ[Z] Z1 σ g where
  toFun d := ⟨gammaSameRadicalTermMap51 τ σ h d.val, by
    apply Subtype.ext
    change g d.val.val = 0
    exact congrArg (fun x : gam τ G => x.val) d.property⟩
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Subtype.ext rfl)

theorem gammaSameRadicalD0Commutes51 (x : gam τ E) :
    gammaSameRadicalCycleMap51 τ σ h g (d0cycle τ f g h1 x) =
      d0cycle σ f g h1 (gammaSameRadicalTermMap51 τ σ h x) :=
  Subtype.ext (Subtype.ext rfl)

def gammaSameRadicalH1Map51 : H1 τ f g h1 →ₗ[Z] H1 σ f g h1 :=
  (LinearMap.range (d0cycle τ f g h1)).mapQ
    (LinearMap.range (d0cycle σ f g h1))
    (gammaSameRadicalCycleMap51 τ σ h g) (by
    rintro d ⟨x,rfl⟩
    exact ⟨gammaSameRadicalTermMap51 τ σ h x,
      (gammaSameRadicalD0Commutes51 τ σ h f g h1 x).symm⟩)

private theorem gammaSameRadicalMapBack51 (x : H1 τ f g h1) :
    gammaSameRadicalH1Map51 σ τ h.symm f g h1
      (gammaSameRadicalH1Map51 τ σ h f g h1 x) = x := by
  obtain ⟨d,rfl⟩ := (LinearMap.range (d0cycle τ f g h1)).mkQ_surjective x
  change (Submodule.Quotient.mk (gammaSameRadicalCycleMap51 σ τ h.symm g
    (gammaSameRadicalCycleMap51 τ σ h g d)) : H1 τ f g h1) = Submodule.Quotient.mk d
  exact congrArg (fun y : Z1 τ g => (Submodule.Quotient.mk y : H1 τ f g h1))
    (Subtype.ext (Subtype.ext rfl))

/-- The canonical identity-of-torsion-subcomplex comparison on H1. -/
def gammaSameRadicalH1Equiv51 : H1 τ f g h1 ≃ₗ[Z] H1 σ f g h1 where
  toFun := gammaSameRadicalH1Map51 τ σ h f g h1
  invFun := gammaSameRadicalH1Map51 σ τ h.symm f g h1
  left_inv := gammaSameRadicalMapBack51 τ σ h f g h1
  right_inv := gammaSameRadicalMapBack51 σ τ h.symm f g h1
  map_add' := (gammaSameRadicalH1Map51 τ σ h f g h1).map_add
  map_smul' := (gammaSameRadicalH1Map51 τ σ h f g h1).map_smul

theorem gammaSameRadicalH1OnCycle51 (d : Z1 τ g) :
    gammaSameRadicalH1Equiv51 τ σ h f g h1 (Submodule.Quotient.mk d) =
      Submodule.Quotient.mk (gammaSameRadicalCycleMap51 τ σ h g d) := rfl

-- Commutes with every genuine lifted chain action, not just a single
-- chosen double-sided normalization on the old Cech coefficient.
theorem gammaSameRadicalH1Natural51 (u0 : E →ₗ[Z] E) (u1 : F →ₗ[Z] F)
    (huf : ∀ x, u1 (f x) = f (u0 x)) (z : H1 τ f g h1) :
    gammaSameRadicalH1Equiv51 τ σ h f g h1 (actualGammaH1Map51 τ f g h1 u0 u1 huf z) =
      actualGammaH1Map51 σ f g h1 u0 u1 huf
        (gammaSameRadicalH1Equiv51 τ σ h f g h1 z) := by
  obtain ⟨d,rfl⟩ := (LinearMap.range (d0cycle τ f g h1)).mkQ_surjective z
  change (Submodule.Quotient.mk (gammaSameRadicalCycleMap51 τ σ h g
    (actualGammaCycleMap51 τ f g h1 u0 u1 huf d)) : H1 σ f g h1) =
      Submodule.Quotient.mk (actualGammaCycleMap51 σ f g h1 u0 u1 huf
        (gammaSameRadicalCycleMap51 τ σ h g d))
  exact congrArg (fun y : Z1 σ g => (Submodule.Quotient.mk y : H1 σ f g h1))
    (Subtype.ext (Subtype.ext rfl))

-- The comparison is independent of any intermediate cofinite generator.
theorem gammaSameRadicalH1Trans51 (ρ : Z)
    (h' : (Ideal.span ({σ} : Set Z)).radical = (Ideal.span ({ρ} : Set Z)).radical)
    (x : H1 τ f g h1) :
    gammaSameRadicalH1Equiv51 σ ρ h' f g h1
      (gammaSameRadicalH1Equiv51 τ σ h f g h1 x) =
      gammaSameRadicalH1Equiv51 τ ρ (h.trans h') f g h1 x := by
  obtain ⟨d,rfl⟩ := (LinearMap.range (d0cycle τ f g h1)).mkQ_surjective x
  change (Submodule.Quotient.mk (gammaSameRadicalCycleMap51 σ ρ h' g
    (gammaSameRadicalCycleMap51 τ σ h g d)) : H1 ρ f g h1) =
      Submodule.Quotient.mk (gammaSameRadicalCycleMap51 τ ρ (h.trans h') g d)
  exact congrArg (fun y : Z1 ρ g => (Submodule.Quotient.mk y : H1 ρ f g h1))
    (Subtype.ext (Subtype.ext rfl))

-- Same scalar restriction on both coefficients; no independent choice
-- of vector-space structure is made for the other generator.
def gammaSameRadicalH1EquivRestricted51 (K : Type u) [CommRing K] (a : K →+* Z) :
    letI : Module K (H1 τ f g h1) := Module.compHom (H1 τ f g h1) a
    letI : Module K (H1 σ f g h1) := Module.compHom (H1 σ f g h1) a
    H1 τ f g h1 ≃ₗ[K] H1 σ f g h1 := by
  letI : Module K (H1 τ f g h1) := Module.compHom (H1 τ f g h1) a
  letI : Module K (H1 σ f g h1) := Module.compHom (H1 σ f g h1) a
  let e := gammaSameRadicalH1Equiv51 τ σ h f g h1
  exact {
    toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun c z => e.map_smul (a c) z }

#print axioms gammaSameRadicalH1EquivRestricted51
#print axioms gammaSameRadicalTermEq51
#print axioms gammaSameRadicalH1Equiv51
#print axioms gammaSameRadicalH1Natural51
#print axioms gammaSameRadicalH1Trans51
end Complex
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
