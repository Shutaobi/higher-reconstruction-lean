import HigherReconstruction.D5GeoCBKEulerPresentation

/-! Compare the canonical augmentation used for ExtST with an actual
projective presentation, including the one in CBK (2.4). The comparison
of the cokernels is independent of both chosen lifting maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Simples.CBKCompare
open LinearMap
open scoped TensorProduct
universe u
variable {F B S T P Q : Type u} [Field F] [Ring B] [Algebra F B]
  [AddCommGroup S] [Module B S] [AddCommGroup T] [Module B T] [Module F T] [IsScalarTower F B T]
  [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
  {p : P →ₗ[B] S} {q : Q →ₗ[B] S}

def restrictKernel (p : P →ₗ[B] S) :
    (P →ₗ[B] T) →ₗ[F] (LinearMap.ker p →ₗ[B] T) where
  toFun f := f.comp (LinearMap.ker p).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Coker (p : P →ₗ[B] S) :=
  (LinearMap.ker p →ₗ[B] T) ⧸ LinearMap.range (restrictKernel (F:=F) (T:=T) p)

structure CoverMap (p : P →ₗ[B] S) (q : Q →ₗ[B] S) where
  app : P →ₗ[B] Q
  read : ∀ x, q (app x) = p x

namespace CoverMap

def kerMap (f : CoverMap p q) : LinearMap.ker p →ₗ[B] LinearMap.ker q :=
  (f.app.comp (LinearMap.ker p).subtype).codRestrict _ fun x =>
    show q (f.app x.val) = 0 by rw [f.read]; exact x.property

def precompose (f : CoverMap p q) :
    (LinearMap.ker q →ₗ[B] T) →ₗ[F] (LinearMap.ker p →ₗ[B] T) where
  toFun g := g.comp f.kerMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pull (f : CoverMap p q) : Coker (F:=F) (T:=T) q →ₗ[F] Coker (F:=F) (T:=T) p :=
  (LinearMap.range (restrictKernel (F:=F) (T:=T) q)).mapQ
    (LinearMap.range (restrictKernel (F:=F) (T:=T) p)) f.precompose (by
      rintro _ ⟨g,rfl⟩
      exact ⟨g.comp f.app,rfl⟩)

def ident (p : P →ₗ[B] S) : CoverMap p p := ⟨LinearMap.id,fun _ => rfl⟩

def thenMap (f : CoverMap p q) {L : Type u} [AddCommGroup L] [Module B L]
    {r : L →ₗ[B] S} (g : CoverMap q r) : CoverMap p r :=
  ⟨g.app.comp f.app,fun x => (g.read (f.app x)).trans (f.read x)⟩

theorem pull_then (f : CoverMap p q) {L : Type u} [AddCommGroup L] [Module B L]
    {r : L →ₗ[B] S} (g : CoverMap q r) :
    (f.thenMap g).pull = (f.pull (F:=F) (T:=T)).comp g.pull := by
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := Submodule.mkQ_surjective _ x
  rfl

theorem pull_ident (p : P →ₗ[B] S) : (ident p).pull (F:=F) (T:=T) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := Submodule.mkQ_surjective _ x
  rfl

theorem pull_independent (f g : CoverMap p q) :
    f.pull (F:=F) (T:=T) = g.pull := by
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := Submodule.mkQ_surjective _ x
  change Submodule.Quotient.mk (f.precompose w) = Submodule.Quotient.mk (g.precompose w)
  rw [Submodule.Quotient.eq]
  let a : P →ₗ[B] LinearMap.ker q :=
    (f.app - g.app).codRestrict _ fun z => by
      change q (f.app z - g.app z) = 0
      rw [map_sub,f.read,g.read,sub_self]
  refine ⟨w.comp a,?_⟩
  apply LinearMap.ext
  intro z
  change w (a z.val) = w (f.kerMap z) - w (g.kerMap z)
  rw [←map_sub]
  rfl

def equiv (f : CoverMap p q) (g : CoverMap q p) :
    Coker (F:=F) (T:=T) q ≃ₗ[F] Coker (F:=F) (T:=T) p where
  toLinearMap := f.pull
  invFun := g.pull (F:=F) (T:=T)
  left_inv x := by
    change ((g.pull (F:=F) (T:=T)).comp f.pull) x = x
    rw [←pull_then,pull_independent (g.thenMap f) (ident q),pull_ident]
    rfl
  right_inv x := by
    change ((f.pull (F:=F) (T:=T)).comp g.pull) x = x
    rw [←pull_then,pull_independent (f.thenMap g) (ident p),pull_ident]
    rfl

end CoverMap

def projectiveComparison [Module.Projective B P] [Module.Projective B Q]
    (p : P →ₗ[B] S) (q : Q →ₗ[B] S)
    (hp : Function.Surjective p) (hq : Function.Surjective q) :
    Coker (F:=F) (T:=T) q ≃ₗ[F] Coker (F:=F) (T:=T) p := by
  let h₁ := Module.projective_lifting_property q p hq
  let h₂ := Module.projective_lifting_property p q hp
  exact CoverMap.equiv ⟨h₁.choose, DFunLike.congr_fun h₁.choose_spec⟩
    ⟨h₂.choose, DFunLike.congr_fun h₂.choose_spec⟩

section Selected
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable [Module F S] [IsScalarTower F B S] [Module.Projective B P]

def selectedExt (p : P →ₗ[B] S) (hp : Function.Surjective p) :
    Coker (F:=F) (T:=T) p ≃ₗ[F] ExtST F B S T := by
  letI : Module.Projective B (B ⊗[F] S) := augmentation_projective F B S
  let a := augment (F:=F) (B:=B) (S:=S)
  have ep : Coker (F:=F) (T:=T) a ≃ₗ[F] ExtST F B S T := extPresentation
  exact (projectiveComparison (F:=F) (T:=T) a p augment_onto hp).trans ep

theorem selected_finrank (p : P →ₗ[B] S) (hp : Function.Surjective p) :
    Module.finrank F (Coker (F:=F) (T:=T) p) = Module.finrank F (ExtST F B S T) :=
  (selectedExt (F:=F) (T:=T) p hp).finrank_eq

#print axioms selected_finrank
#print axioms selectedExt
end Selected

#print axioms CoverMap.pull_independent
#print axioms projectiveComparison
end HigherReconstruction.D5Contact.Formal.Geometry.Simples.CBKCompare
