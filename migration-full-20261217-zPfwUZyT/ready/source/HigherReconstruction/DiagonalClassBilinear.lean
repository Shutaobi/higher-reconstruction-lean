import HigherReconstruction.DiagonalClassCompose

/-! # Bilinearity of the reassociated composition -/
namespace HigherReconstruction.DiagonalClasses
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n m t : ℤ}

theorem add_compose (e : n+m=t) (x y : H (maps N P) n) (z : H (maps M N) m) :
    compose e (x+y) z = compose e x z + compose e y z := by
  obtain ⟨x,rfl⟩ := (exacts (maps N P) n).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (maps N P) n).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (exacts (maps M N) m).mkQ_surjective z
  rw [← map_add,compose_cls,compose_cls,compose_cls,← map_add]
  rfl

theorem compose_add (e : n+m=t) (x : H (maps N P) n) (y z : H (maps M N) m) :
    compose e x (y+z) = compose e x y + compose e x z := by
  obtain ⟨x,rfl⟩ := (exacts (maps N P) n).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (maps M N) m).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (exacts (maps M N) m).mkQ_surjective z
  rw [← map_add,compose_cls,compose_cls,compose_cls,← map_add]
  exact congrArg (cls (maps M P) t) (Subtype.ext (times_add e x.val y.val z.val))

theorem smul_compose (e : n+m=t) (a : Λ) (x : H (maps N P) n) (y : H (maps M N) m) :
    compose e (a • x) y = a • compose e x y := by
  obtain ⟨x,rfl⟩ := (exacts (maps N P) n).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (maps M N) m).mkQ_surjective y
  rw [← map_smul,compose_cls,compose_cls,← map_smul]
  rfl

theorem compose_smul (e : n+m=t) (a : Λ) (x : H (maps N P) n) (y : H (maps M N) m) :
    compose e x (a • y) = a • compose e x y := by
  obtain ⟨x,rfl⟩ := (exacts (maps N P) n).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (maps M N) m).mkQ_surjective y
  rw [← map_smul,compose_cls,compose_cls,← map_smul]
  apply congrArg (cls (maps M P) t)
  apply Subtype.ext
  apply graded_ext
  intro X q r h z
  exact map_smul (x.val.val X (m+q) r ⟨by omega⟩) a _

#print axioms add_compose
#print axioms compose_smul
end
end HigherReconstruction.DiagonalClasses
