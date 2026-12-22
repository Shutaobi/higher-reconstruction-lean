import HigherReconstruction.DiagonalActionCycles

/-! # Composition acts on the unit by the right action of a lifted arrow -/
namespace HigherReconstruction.DiagonalAction
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched DiagonalClasses DiagonalWeights
universe u v w
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P : ModuleR Q} {X : Q.Obj} {n m t : ℤ}

variable (R : Resolution M) (u : cycles (M.c X) 0)

theorem act_cycle (z : cycles (maps R.J R.J) n) (x : cycles (M.c X) n)
    (h : act R (X := X) u n (cls (maps R.J R.J) n z) = cls (M.c X) n x) :
    cls (R.J.c X) n (applyCycle (X := X) (add_zero n) z (onCycles (R.unit.atObj X) 0 u)) =
      cls (R.J.c X) n (onCycles (R.unit.atObj X) n x) := by
  have he := act_spec R (X := X) u (cls (maps R.J R.J) n z)
  rw [h] at he
  exact he.symm

theorem act_mult (s : cycles (Q.arrows X X) m)
    (x : cycles (M.c X) n) (f : H (maps R.J R.J) n) (g : H (maps R.J R.J) m)
    (hf : act R (X := X) u n f = cls (M.c X) n x)
    (hg : act R (X := X) u m g =
      cls (M.c X) m (byArrow (M := M) (X := X) (zero_add m) u s)) :
    act R (X := X) u (n+m) (mult f g) =
      cls (M.c X) (n+m) (byArrow (M := M) (X := X) rfl x s) := by
  obtain ⟨z,rfl⟩ := (exacts (maps R.J R.J) n).mkQ_surjective f
  obtain ⟨w,rfl⟩ := (exacts (maps R.J R.J) m).mkQ_surjective g
  let v := onCycles (R.unit.atObj X) 0 u
  have hz := act_cycle R (X := X) u z x hf
  have hw := act_cycle R (X := X) u w _ hg
  have hu : onCycles (R.unit.atObj X) m (byArrow (M := M) (X := X) (zero_add m) u s) =
      byArrow (M := R.J) (X := X) (zero_add m) v s :=
    Subtype.ext (R.unit.natural _ _ _ (zero_add m) s.val u.val)
  rw [hu] at hw
  apply (onH_bij (R.unit.atObj X) (R.iso X) _).1
  rw [mult_cls,act_spec,onH_cls,onH_cls,onH_cls]
  have h : onCycles (test R.J (M := M) (X := X) u) (n+m)
      (onCycles (out R) (n+m) (cMult z w)) =
      applyCycle (X := X) rfl z (applyCycle (X := X) (add_zero m) w v) :=
    Subtype.ext (times_at rfl z.val w.val X (add_zero _) (add_zero m) v.val)
  rw [h,applyCycle_congr (X := X) rfl z hw]
  have hs : applyCycle (X := X) rfl z (byArrow (M := R.J) (X := X) (zero_add m) v s) =
      byArrow (M := R.J) (X := X) rfl (applyCycle (X := X) (add_zero n) z v) s :=
    Subtype.ext (z.val.property (zero_add m) (add_zero n) rfl rfl s.val v.val)
  rw [hs,byArrow_congr (M := R.J) (X := X) rfl s hz]
  exact congrArg (cls (R.J.c X) (n+m)) (Subtype.ext (R.unit.natural _ _ _ rfl s.val x.val).symm)

#print axioms act_mult
end
end HigherReconstruction.DiagonalAction
