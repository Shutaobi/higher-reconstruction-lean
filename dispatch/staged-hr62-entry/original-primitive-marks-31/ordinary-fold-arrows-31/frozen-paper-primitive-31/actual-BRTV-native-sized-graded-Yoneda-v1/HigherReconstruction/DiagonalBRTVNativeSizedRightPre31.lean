import HigherReconstruction.DiagonalBRTVNativeSizedRightHom31

/-! Same frozen proofs, now without a small object universe.


# Contravariance in an actual module map

No injectivity, projectivity, or homotopy argument is needed for the
strict restriction and compatibility maps.
-/
namespace HigherReconstruction.DiagonalNativeSizedRight31
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,v} Λ}
    {M N P : ModuleR Q}

def preApp (i : Natural M N) (P : ModuleR Q) (n : ℤ) :
    (maps N P).X n →ₗ[Λ] (maps M P).X n := {
    toFun f := ⟨fun X q t e => (f.val X q t e).comp ((i.atObj X).app q),by
      intro X Y q r s t m a b c e g x
      rw [LinearMap.comp_apply,i.natural]
      exact f.property a b c e g _⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def before (i : Natural M N) (P : ModuleR Q) : Chain (maps N P) (maps M P) where
  app := preApp i P
  comm n f := by
    apply graded_ext
    intro X q t e x
    obtain ⟨rfl⟩ : n+q+1=t := by omega
    change ((maps M P).d n (preApp i P n f)).val X q (n+q+1) ⟨e⟩ x =
      ((maps N P).d n f).val X q (n+q+1) ⟨e⟩ ((i.atObj X).app q x)
    rw [maps_d _ X rfl,maps_d _ X rfl,(i.atObj X).comm]
    rfl

theorem before_apply (i : Natural M N) (P : ModuleR Q) (n : ℤ)
    (f : (maps N P).X n) (X : Q.Obj) {q t : ℤ} (e : n+q=t) (x : (M.c X).X q) :
    ((before i P).app n f).val X q t ⟨e⟩ x = f.val X q t ⟨e⟩ ((i.atObj X).app q x) :=
  rfl

def KInjective (P : ModuleR Q) : Prop :=
  ∀ (M N : ModuleR Q) (i : Natural M N), i.QuasiIso → Quasi (before i P)

/-- A chosen K-injective target computes RHom(−,M) by strict maps into J. -/
structure Resolution (M : ModuleR Q) where
  J : ModuleR Q
  unit : Natural M J
  iso : unit.QuasiIso
  localizes : KInjective J

#print axioms before
#print axioms before_apply
end
end HigherReconstruction.DiagonalNativeSizedRight31
