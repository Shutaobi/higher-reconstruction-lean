import HigherReconstruction.D5GeoCompletedChartLift

/-! Comparison with the same section before choosing a disk. The last
lemma is extensionality on those *original* sections; neither a new
basis nor independently chosen lifts are needed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open TensorProduct
universe u
section
variable {B O D Z : Type u} [CommRing B] [CommRing O] [CommRing D]
    [CommRing Z] [Algebra B O] [Algebra O D] [Algebra D Z]
    {N : Type u} [AddCommGroup N] [Module B N]
    [Module D (O ⊗[B] N)] [IsScalarTower O D (O ⊗[B] N)]
    {W : Type u} [AddCommGroup W] [Module Z W]

theorem original_ext {f g : Z ⊗[D] (O ⊗[B] N) →ₗ[Z] W}
    (h : ∀ n : N, f ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] n)) =
        g ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] n))) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul a m =>
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul b n =>
      rw [show b ⊗ₜ[B] n = (algebraMap O D b) • ((1 : O) ⊗ₜ[B] n) by
            rw [IsScalarTower.algebraMap_smul D b, TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        show ∀ y : O ⊗[B] N, a ⊗ₜ[D] y = a • ((1 : Z) ⊗ₜ[D] y) by
          intro y; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        one_tmul_scale, map_smul, map_smul, map_smul, map_smul, h]
end

section
variable {B O U D Z : Type u} [CommRing B] [CommRing O] [CommRing U] [CommRing D]
  [CommRing Z] [Algebra B O] [Algebra B U] [Algebra O D] [Algebra D Z] [Algebra U Z]
  {N : Type u} [AddCommGroup N] [Module B N] [Module U N] [IsScalarTower B U N]
  [Module D (O ⊗[B] N)] [IsScalarTower O D (O ⊗[B] N)]
  (L : Square B O U D Z)

def forward (h : Original L N) : Z ⊗[D] (O ⊗[B] N) →ₗ[Z] Z ⊗[U] N :=
  extend (diskLift L N) (disk_compatible L h)

def backward (h : Original L N) : Z ⊗[U] N →ₗ[Z] Z ⊗[D] (O ⊗[B] N) := by
  let f := (TensorProduct.mk D Z (O ⊗[B] N) 1).toAddMonoidHom.comp
    (TensorProduct.mk B O N 1).toAddMonoidHom
  refine extend f ?_
  intro u n
  change (1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] (u • n)) =
    algebraMap U Z u • ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] n))
  rw [←h u n, one_tmul_scale, L.fixed]

theorem forward_original (h : Original L N) (n : N) :
    forward L h ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] n)) = (1 : Z) ⊗ₜ[U] n := by
  rw [forward, extend_tmul, one_smul, disk_one]

omit [IsScalarTower B U N] [IsScalarTower O D (O ⊗[B] N)] in
theorem backward_original (h : Original L N) (n : N) :
    backward L h ((1 : Z) ⊗ₜ[U] n) = (1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] n) := by
  change (1 : Z) • ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] n)) = _
  rw [one_smul]

def term (h : Original L N) : Z ⊗[D] (O ⊗[B] N) ≃ₗ[Z] Z ⊗[U] N := by
  apply LinearEquiv.ofLinear (forward L h) (backward L h)
  · apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add,hy,hz]
    | tmul a n =>
      rw [show a ⊗ₜ[U] n = a • ((1 : Z) ⊗ₜ[U] n) by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]]
      simp only [map_smul,LinearMap.comp_apply,backward_original,forward_original,LinearMap.id_apply]
  · apply original_ext
    intro n
    simp only [LinearMap.comp_apply,forward_original,backward_original,LinearMap.id_apply]

theorem term_original (h : Original L N) (n : N) :
    term L h ((1 : Z) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] n)) = (1 : Z) ⊗ₜ[U] n :=
  forward_original L h n

variable {P : Type u} [AddCommGroup P] [Module B P] [Module U P] [IsScalarTower B U P]
  [Module D (O ⊗[B] P)] [IsScalarTower O D (O ⊗[B] P)]

theorem term_natural (hN : Original L N) (hP : Original L P)
    (f : N →ₗ[U] P) (g : O ⊗[B] N →ₗ[D] O ⊗[B] P)
    (hg : ∀ n : N, g ((1 : O) ⊗ₜ[B] n) = (1 : O) ⊗ₜ[B] (f n))
    (x : Z ⊗[D] (O ⊗[B] N)) :
    term L hP (g.baseChange Z x) = f.baseChange Z (term L hN x) := by
  have he : (term L hP).toLinearMap.comp (g.baseChange Z) =
      (f.baseChange Z).comp (term L hN).toLinearMap := by
    apply original_ext
    intro n
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.baseChange_tmul,hg,term_original]
  exact LinearMap.congr_fun he x
end

#print axioms original_ext
#print axioms term
#print axioms term_original
#print axioms term_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
