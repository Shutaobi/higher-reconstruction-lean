import HigherReconstruction.DiagonalClassProduct

/-! # Reassociated composition in the actual cohomology of enriched maps -/
namespace HigherReconstruction.DiagonalClasses
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n m t : ℤ}

def cCompose (e : n+m=t) (x : cycles (maps N P) n) (y : cycles (maps M N) m) :
    cycles (maps M P) t :=
  ⟨times e x.val y.val,times_closed _ x.property y.property⟩

def compose (e : n+m=t) (x : H (maps N P) n) (y : H (maps M N) m) :
    H (maps M P) t :=
  e ▸ mult x y

theorem compose_cls (e : n+m=t) (x : cycles (maps N P) n) (y : cycles (maps M N) m) :
    compose e (cls (maps N P) n x) (cls (maps M N) m y) =
      cls (maps M P) t (cCompose e x y) := by
  subst t
  exact mult_cls x y

theorem compose_assoc {r s l : ℤ} (a : n+m=t) (b : t+r=l) (c : m+r=s) (d : n+s=l)
    (x : H (maps N P) n) (y : H (maps M N) m) (z : H (maps J M) r) :
    compose b (compose a x y) z = compose d x (compose c y z) := by
  obtain ⟨x,rfl⟩ := (exacts (maps N P) n).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (maps M N) m).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (exacts (maps J M) r).mkQ_surjective z
  rw [compose_cls,compose_cls,compose_cls,compose_cls]
  exact congrArg (cls (maps J P) l) (Subtype.ext (times_assoc a b c d x.val y.val z.val))

theorem compose_id (x : H (maps M N) n) : compose (add_zero n) x (idClass M) = x := by
  obtain ⟨x,rfl⟩ := (exacts (maps M N) n).mkQ_surjective x
  rw [idClass,compose_cls]
  exact congrArg (cls (maps M N) n) (Subtype.ext (times_one x.val))

theorem id_compose (x : H (maps M N) n) : compose (zero_add n) (idClass N) x = x := by
  obtain ⟨x,rfl⟩ := (exacts (maps M N) n).mkQ_surjective x
  rw [idClass,compose_cls]
  exact congrArg (cls (maps M N) n) (Subtype.ext (one_times x.val))

def arrowClass (f : Natural M N) := cls (maps M N) 0 ⟨closedMap f,closed_d _⟩

theorem compose_arrow (x : H (maps N P) n) (f : Natural M N) :
    compose (add_zero n) x (arrowClass f) = onH (before f P) n x := by
  obtain ⟨x,rfl⟩ := (exacts (maps N P) n).mkQ_surjective x
  rw [arrowClass,compose_cls,onH_cls]
  exact congrArg (cls (maps M P) n) (Subtype.ext (before_eq f x.val).symm)

#print axioms compose_assoc
#print axioms compose_id
#print axioms compose_arrow
end
end HigherReconstruction.DiagonalClasses
