import HigherReconstruction.D5GeoSimpleMatrix

/-!
The same cochain model with distinct source and target. The formula
for the mixed pair will also force uniqueness of the simple module.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Simples
open HHPrimitive
universe u
variable {F B S : Type u} [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]

def mixedZ (F B S T : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
    [AddCommGroup T] [Module F T] [Module B T] [IsScalarTower F B T] :
    Submodule F (B →ₗ[F] S →ₗ[F] T) where
  carrier := {d | ∀ (a b : B) (x : S), d (a*b) x = a • d b x + d a (b • x)}
  zero_mem' := by intro a b x; simp
  add_mem' {d g} hd hg := by
    intro a b x
    simp only [LinearMap.add_apply,hd a b x,hg a b x,smul_add]
    abel
  smul_mem' c d hd := by
    intro a b x
    simp only [LinearMap.smul_apply,hd a b x,smul_add,smul_comm c a]

def mixedD (F B S T : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
    [AddCommGroup T] [Module F T] [Module B T] [IsScalarTower F B T] :
    (S →ₗ[F] T) →ₗ[F] mixedZ F B S T where
  toFun j := ⟨defect j,defect_law j⟩
  map_add' j k := by
    apply Subtype.ext
    refine LinearMap.ext fun a => LinearMap.ext fun x => ?_
    change a • (j x+k x)-(j (a • x)+k (a • x)) =
      (a • j x-j (a • x))+(a • k x-k (a • x))
    rw [smul_add]
    abel
  map_smul' c j := by
    apply Subtype.ext
    refine LinearMap.ext fun a => LinearMap.ext fun x => ?_
    change a • (c • j x) - c • j (a • x) = c • (a • j x-j (a • x))
    rw [smul_comm a c,smul_sub]

def mixedB (F B S T : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
    [AddCommGroup T] [Module F T] [Module B T] [IsScalarTower F B T] :
    Submodule F (mixedZ F B S T) where
  carrier := Set.range (mixedD F B S T)
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨j,rfl⟩ ⟨k,rfl⟩
    exact ⟨j+k,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨j,rfl⟩
    exact ⟨c • j,map_smul _ _ _⟩

abbrev ExtST (F B S T : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup S] [Module F S] [Module B S] [IsScalarTower F B S]
    [AddCommGroup T] [Module F T] [Module B T] [IsScalarTower F B T] :=
  modImage (V:=↥(mixedZ F B S T)) (F:=F) (mixedB F B S T)


theorem self_model : Module.finrank F (ExtST F B S S)=
    Module.finrank F (ExtOne F B S) := rfl

variable {T : Type u} [AddCommGroup T] [Module F T] [Module B T] [IsScalarTower F B T]
  [Module.Finite F S] [Module.Finite F T] [IsSimpleModule B S] [IsSimpleModule B T]

theorem iso_of_hom (d : Module.finrank F (S →ₗ[B] T)≠0) :
    Nonempty (S ≃ₗ[B] T) := by
  letI : Module.Finite F (S →ₗ[B] T) := finite_Hom
  have nt : Nontrivial (S →ₗ[B] T) :=
    not_subsingleton_iff_nontrivial.mp (fun h => d (Module.finrank_zero_iff.mpr h))
  obtain ⟨f,hf⟩ := exists_ne (0:S →ₗ[B] T)
  exact ⟨LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)⟩

theorem iso_of_pair
    (e : Module.finrank F (ExtST F B S T) + 2 =
      Module.finrank F (S →ₗ[B] T) + Module.finrank F (T →ₗ[B] S)) :
    Nonempty (S ≃ₗ[B] T) := by
  by_cases h : Module.finrank F (S →ₗ[B] T)=0
  · obtain ⟨f⟩ := iso_of_hom (F:=F) (B:=B) (S:=T) (T:=S) (by omega)
    exact ⟨f.symm⟩
  · exact iso_of_hom h

end Simples
end HigherReconstruction.D5Contact.Formal.Geometry
