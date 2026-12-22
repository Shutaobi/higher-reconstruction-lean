import HigherReconstruction.PeifferRegularReduction

/-! # Scalar restriction to the special fibre -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {R B M N : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

namespace Variable
variable (d : Variable R B)
  [Module R M] [IsScalarTower R B M] [Module R N] [IsScalarTower R B N]

def res (p : M →ₗ[B] N) : d.Red M →ₗ[R] d.Red N :=
  (d.map p).restrictScalars R

theorem smul_eq (b : B) (z : d.Red M) : b • z = (d.rho b) • z := by
  obtain ⟨u,g⟩ := (d.ker (b-algebraMap R B (d.rho b))).mp
    (by rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,sub_self])
  rw [← IsScalarTower.algebraMap_smul B (d.rho b) z,←sub_eq_zero,← sub_smul,
    g,mul_smul,killed]

def extend (f : d.Red M →ₗ[R] d.Red N) : d.Red M →ₗ[B] d.Red N where
  toFun := f
  map_add' := map_add f
  map_smul' b z := by
    change f (b • z) = b • f z
    exact (congrArg f (d.smul_eq b z)).trans ((map_smul f (d.rho b) z).trans
      (d.smul_eq b (f z)).symm)

theorem free_reg (m : ℕ) : d.Reg (Fin m → B) := by
  intro x y eq
  exact funext fun j => d.regular (congrFun eq j)

omit [Module R M] [IsScalarTower R B M] [Module R N] [IsScalarTower R B N] in
theorem sub_reg (p : M →ₗ[B] N) (reg : d.Reg M) : d.Reg (LinearMap.ker p) := by
  intro x y eq
  exact Subtype.ext (reg (congrArg Subtype.val eq))

def specialize (m : ℕ) : (Fin m → B) →ₗ[R] (Fin m → R) where
  toFun f i := d.rho (f i)
  map_add' f g := funext fun i => map_add _ (f i) (g i)
  map_smul' c f := funext fun i => map_smul d.rho.toLinearMap c (f i)

theorem specialize_zero (m : ℕ) (f : Fin m → B) :
    d.specialize m f = 0 ↔ d.π _ f = 0 := by
  rw [d.zero]
  constructor
  · intro h
    choose t ht using fun j => (d.ker (f j)).mp (congrFun h j)
    exact ⟨t,funext fun j => (ht j).symm⟩
  · rintro ⟨v,rfl⟩
    exact funext fun j => (d.ker _).mpr ⟨v j,rfl⟩

theorem free_proj (m : ℕ) : Module.Projective R (d.Red (Fin m → B)) := by
  let p := (d.π (Fin m → B)).restrictScalars R
  have e (x) : d.specialize m x = 0 ↔ p x = 0 := d.specialize_zero m x
  obtain ⟨φ,t⟩ := Embedding.descend p (d.onto _) (d.specialize m)
    (fun x hx => (e x).mpr hx)
  have bij : Function.Bijective φ := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      obtain ⟨x,rfl⟩ := (show Function.Surjective p from d.onto _) z
      rw [t] at hz
      exact (e x).mp hz
    · intro f
      refine ⟨p fun j => algebraMap R B (f j),?_⟩
      rw [t]
      exact funext fun j => d.rho.commutes (f j)
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective φ bij).symm

#print axioms free_proj
#print axioms extend
end Variable
end HigherReconstruction.FiniteQuotient

