import HigherReconstruction.DiagonalActionEvaluation

/-!
# Action of a closed right-linear transformation on a cycle of any degree

The sign on a homotopy of the input is checked using the actual
differential in the enriched Hom complex.
-/
namespace HigherReconstruction.DiagonalAction
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched DiagonalClasses DiagonalWeights
universe u v w
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P : ModuleR Q} {X : Q.Obj} {n m t : ℤ}

def applyCycle (e : n+m=t) (z : cycles (maps M N) n) (x : cycles (M.c X) m) :
    cycles (N.c X) t := by
  refine ⟨z.val.val X m t ⟨e⟩ x.val,?_⟩
  have hz := maps_d z.val X e x.val
  rw [show (M.c X).d m x.val = 0 from x.property,map_zero,twist_zero,sub_zero,
    show (maps M N).d n z.val = 0 from z.property] at hz
  exact hz.symm

theorem applyCycle_congr (e : n+m=t) (z : cycles (maps M N) n)
    {x y : cycles (M.c X) m} (h : cls (M.c X) m x = cls (M.c X) m y) :
    cls (N.c X) t (applyCycle (X := X) e z x) =
      cls (N.c X) t (applyCycle (X := X) e z y) := by
  obtain ⟨l,rfl⟩ : ∃ l : ℤ,m=l+1 := ⟨m-1,by omega⟩
  obtain ⟨rfl⟩ : n+l+1=t := by omega
  obtain ⟨a,ha⟩ := (boundary_at _).mp ((cls_eq _ _).mp h)
  apply (cls_eq _ _).mpr
  change z.val.val X (l+1) (n+l+1) ⟨e⟩ x.val - z.val.val X (l+1) (n+l+1) ⟨e⟩ y.val ∈ _
  rw [← map_sub,← ha,boundary_at]
  have hz := maps_d z.val X (rfl : n+l=n+l) a
  rw [show (maps M N).d n z.val = 0 from z.property] at hz
  have he := sub_eq_zero.mp hz.symm
  refine ⟨twist n (z.val.val X l (n+l) ⟨rfl⟩ a),?_⟩
  rw [twist_map,he]
  unfold twist
  split <;> simp

def byArrow (e : n+m=t) (x : cycles (M.c X) n) (s : cycles (Q.arrows X X) m) :
    cycles (M.c X) t := by
  refine ⟨M.act n m t e s.val x.val,?_⟩
  change (M.c X).d t _ = 0
  rw [act_d _ e,show (M.c X).d n x.val = 0 from x.property,
    show (Q.arrows X X).d m s.val = 0 from s.property,map_zero,map_zero,LinearMap.zero_apply,
    twist_zero,zero_add]

theorem byArrow_congr (e : n+m=t) (s : cycles (Q.arrows X X) m)
    {x y : cycles (M.c X) n} (h : cls (M.c X) n x = cls (M.c X) n y) :
    cls (M.c X) t (byArrow (M := M) (X := X) e x s) =
      cls (M.c X) t (byArrow (M := M) (X := X) e y s) := by
  obtain ⟨l,rfl⟩ : ∃ l : ℤ,n=l+1 := ⟨n-1,by omega⟩
  obtain ⟨rfl⟩ : l+m+1=t := by omega
  obtain ⟨a,ha⟩ := (boundary_at _).mp ((cls_eq _ _).mp h)
  apply (cls_eq _ _).mpr
  change M.act _ _ _ e s.val x.val - M.act _ _ _ e s.val y.val ∈ _
  rw [← map_sub,← ha,boundary_at]
  refine ⟨M.act l m _ rfl s.val a,?_⟩
  rw [act_d M rfl,show (Q.arrows X X).d m s.val = 0 from s.property,
      map_zero,LinearMap.zero_apply,twist_zero,add_zero]

#print axioms applyCycle_congr
#print axioms byArrow_congr
end
end HigherReconstruction.DiagonalAction
