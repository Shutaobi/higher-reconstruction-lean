import HigherReconstruction.PaperJoins.Sec051SameResolutionCofiniteGammaH1
import HigherReconstruction.PaperJoins.Sec051ActualNativeCrossGammaCofinalLayerBridge

/- Changing either cofinite central generator commutes with the actual
cross-centre chain maps. The same source and target complexes and the
same semilinear lifts are used, not independently chosen comparisons. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
universe u

section ChangedClearance
variable {Z W : Type u} [CommRing Z] [CommRing W]
variable (α : Z →+* W) (t t' : Z) (s s' : W)
variable (ht : (Ideal.span ({t} : Set Z)).radical =
    (Ideal.span ({t'} : Set Z)).radical)
variable (hs : (Ideal.span ({s} : Set W)).radical =
    (Ideal.span ({s'} : Set W)).radical)

-- Any existing cofinal denominator clears after either change of
-- generator. This requires no positivity or regularity of any parameter.
include ht hs in
theorem changedCofinalClearance51 (m : ℕ) (c : W) (clear : s^m = α t * c) :
    ∃ (m' : ℕ) (c' : W), s'^m' = α t' * c' := by
  have htp : t ∈ (Ideal.span ({t'} : Set Z)).radical :=
    ht ▸ (Ideal.le_radical (Ideal.mem_span_singleton_self t))
  have hsn : s' ∈ (Ideal.span ({s} : Set W)).radical :=
    hs.symm ▸ (Ideal.le_radical (Ideal.mem_span_singleton_self s'))
  obtain ⟨p,hp⟩ := htp
  obtain ⟨n,hn⟩ := hsn
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hp
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton'.mp hn
  have ha' : t^p = t' * a := by
    rw [mul_comm t' a]
    exact ha.symm
  have hd' : s'^n = s * d := by
    rw [mul_comm s d]
    exact hd.symm
  refine ⟨n*(m*p), α a * c^p * d^(m*p),?_⟩
  calc
    s'^(n*(m*p)) = (s'^n)^(m*p) := pow_mul _ _ _
    _ = (s*d)^(m*p) := by rw [hd']
    _ = (s^m)^p * d^(m*p) := by rw [mul_pow,pow_mul s m p]
    _ = (α t * c)^p * d^(m*p) := by rw [clear]
    _ = α (t^p) * c^p * d^(m*p) := by rw [mul_pow,map_pow]
    _ = α t' * (α a * c^p * d^(m*p)) := by
      rw [ha',map_mul]
      ac_rfl
end ChangedClearance

section SameActualComplexes
variable {Z W : Type u} [CommRing Z] [CommRing W]
variable [IsNoetherianRing Z] [IsNoetherianRing W]
variable (α : Z →+* W) (t t' : Z) (s s' : W)
variable (ht : (Ideal.span ({t} : Set Z)).radical =
    (Ideal.span ({t'} : Set Z)).radical)
variable (hs : (Ideal.span ({s} : Set W)).radical =
    (Ideal.span ({s'} : Set W)).radical)
variable (m m' : ℕ) (c c' : W)
variable (clear : s^m = α t * c) (clear' : s'^m' = α t' * c')
variable {E F G E' F' G' : Type u}
variable [AddCommGroup E] [Module Z E] [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]
variable [AddCommGroup E'] [Module W E'] [AddCommGroup F'] [Module W F'] [AddCommGroup G'] [Module W G']
variable (f : E →ₗ[Z] F) (g : F →ₗ[Z] G) (h1 : LinearMap.ker g = LinearMap.range f)
variable (f' : E' →ₗ[W] F') (g' : F' →ₗ[W] G') (h1' : LinearMap.ker g' = LinearMap.range f')
variable (u0 : E →ₛₗ[α] E') (u1 : F →ₛₗ[α] F')
variable (huf : ∀ e, u1 (f e) = f' (u0 e))

-- Both actual cycle routes have precisely the underlying u1(d).
theorem cofinalGammaCycleChangeGenerators51 (d : Z1 t g) :
    gammaSameRadicalCycleMap51 s s' hs g'
      (cofinalGammaCycleMap51 α t s m c clear f g h1 f' g' h1' u0 u1 huf d) =
      cofinalGammaCycleMap51 α t' s' m' c' clear' f g h1 f' g' h1' u0 u1 huf
        (gammaSameRadicalCycleMap51 t t' ht g d) :=
  Subtype.ext (Subtype.ext rfl)

-- Identity on cycles commutes with the actual cross-centre quotient map.
theorem cofinalGammaH1ChangeGenerators51 (z : H1 t f g h1) :
    gammaSameRadicalH1Equiv51 s s' hs f' g' h1'
      (cofinalGammaH1Map51 α t s m c clear f g h1 f' g' h1' u0 u1 huf z) =
      cofinalGammaH1Map51 α t' s' m' c' clear' f g h1 f' g' h1' u0 u1 huf
        (gammaSameRadicalH1Equiv51 t t' ht f g h1 z) := by
  obtain ⟨d,rfl⟩ := (LinearMap.range (d0cycle t f g h1)).mkQ_surjective z
  change (Submodule.Quotient.mk (gammaSameRadicalCycleMap51 s s' hs g'
    (cofinalGammaCycleMap51 α t s m c clear f g h1 f' g' h1' u0 u1 huf d)) :
    H1 s' f' g' h1') =
    Submodule.Quotient.mk
      (cofinalGammaCycleMap51 α t' s' m' c' clear' f g h1 f' g' h1' u0 u1 huf
        (gammaSameRadicalCycleMap51 t t' ht g d))
  exact congrArg (fun y : Z1 s' g' => (Submodule.Quotient.mk y : H1 s' f' g' h1'))
    (cofinalGammaCycleChangeGenerators51 α t t' s s' ht hs m m' c c' clear clear'
      f g h1 f' g' h1' u0 u1 huf d)

-- Given the verified actual chain realization of the specified old phi,
-- the genuine new map is its canonical generator-change conjugate.
theorem specifiedPhiAtChangedGenerators51 (given : H1 t f g h1 → H1 s f' g' h1')
    (hgiven : ∀ z, cofinalGammaH1Map51 α t s m c clear f g h1 f' g' h1' u0 u1 huf z = given z)
    (z' : H1 t' f g h1) :
    cofinalGammaH1Map51 α t' s' m' c' clear' f g h1 f' g' h1' u0 u1 huf z' =
      gammaSameRadicalH1Equiv51 s s' hs f' g' h1'
        (given ((gammaSameRadicalH1Equiv51 t t' ht f g h1).symm z')) := by
  obtain ⟨z,rfl⟩ := (gammaSameRadicalH1Equiv51 t t' ht f g h1).surjective z'
  rw [LinearEquiv.symm_apply_apply]
  exact (cofinalGammaH1ChangeGenerators51 α t t' s s' ht hs m m' c c' clear clear'
    f g h1 f' g' h1' u0 u1 huf z).symm.trans
    (congrArg (gammaSameRadicalH1Equiv51 s s' hs f' g' h1') (hgiven z))

#print axioms changedCofinalClearance51
#print axioms cofinalGammaH1ChangeGenerators51
#print axioms specifiedPhiAtChangedGenerators51
end SameActualComplexes
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
