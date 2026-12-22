import HigherReconstruction.DiagonalClassProduct

/-!
# Evaluation at a closed degree-zero element through a K-injective replacement

Both the right module and the resolution are arbitrary. The output is
a class in the original module, not in a replacement chosen afterwards.
-/
namespace HigherReconstruction.DiagonalAction
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched DiagonalClasses DiagonalWeights
universe u v w
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P : ModuleR Q} {X : Q.Obj} {n : ℤ}

def test (N : ModuleR Q) (y : cycles (M.c X) 0) : Chain (maps M N) (N.c X) where
  app n := {
    toFun f := f.val X 0 n ⟨add_zero n⟩ y.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  comm n f := by
    change (N.c X).d n (f.val X 0 n ⟨add_zero n⟩ y.val) =
      ((maps M N).d n f).val X 0 (n+1) ⟨add_zero _⟩ y.val
    rw [maps_d f X (add_zero n),show (M.c X).d 0 y.val = 0 from y.property,
      map_zero,twist_zero,sub_zero]

def act (R : Resolution M) (y : cycles (M.c X) 0) (n : ℤ) :
    H (maps R.J R.J) n →ₗ[Λ] H (M.c X) n :=
  (iso (R.unit.atObj X) (R.iso X) n).symm.toLinearMap.comp
    ((onH (test R.J (M := M) (X := X) y) n).comp (onH (out R) n))

theorem act_spec (R : Resolution M) (y : cycles (M.c X) 0)
    (z : H (maps R.J R.J) n) :
    onH (R.unit.atObj X) n (act R y n z) =
      onH (test R.J (M := M) (X := X) y) n (onH (out R) n z) :=
  (iso (R.unit.atObj X) (R.iso X) n).apply_symm_apply _

theorem act_pre (R : Resolution N) (i : Natural M N)
    (y : cycles (M.c X) 0) (x : H (maps R.J R.J) n) :
    onH (test R.J (M := N) (X := X) (onCycles (i.atObj X) 0 y)) n (onH (out R) n x) =
      onH (test R.J (M := M) (X := X) y) n
        (onH (before (R.unit.comp i) R.J) n x) := by
  obtain ⟨z,rfl⟩ := (exacts (maps R.J R.J) n).mkQ_surjective x
  rfl

theorem act_post (i : Natural M N) (y : cycles (M.c X) 0)
    (x : cycles (maps M M) n) (z : cycles (maps M N) n)
    (h : z.val = times (zero_add n) (closedMap i) x.val) :
    onH (test N (M := M) (X := X) y) n (cls (maps M N) n z) =
      onH (i.atObj X) n
        (onH (test M (M := M) (X := X) y) n (cls (maps M M) n x)) := by
  rw [onH_cls,onH_cls,onH_cls]
  apply congrArg (cls (N.c X) n)
  apply Subtype.ext
  change z.val.val X 0 n ⟨add_zero n⟩ y.val =
    (i.atObj X).app n (x.val.val X 0 n ⟨add_zero n⟩ y.val)
  rw [h,times_at _ _ _ _ _ (add_zero n)]
  rfl

#print axioms test
#print axioms act_spec
#print axioms act_pre
#print axioms act_post
end
end HigherReconstruction.DiagonalAction
