import HigherReconstruction.DiagonalDGA
import HigherReconstruction.DiagonalClassProduct

/-! # Product of classes induced by the original dg algebra product -/
namespace HigherReconstruction.DiagonalDGA.Algebra
noncomputable section
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalClasses
universe u v
variable {R : Type u} [CommRing R] (A : Algebra.{u,v} R) {p q t : ℤ}

def cycleMul (e : p+q=t) (x : cycles A.c p) (y : cycles A.c q) : cycles A.c t := by
  refine ⟨A.m e x.val y.val,?_⟩
  change A.c.d t _ = 0
  rw [A.leibniz,show A.c.d p x.val = 0 from x.property,show A.c.d q y.val = 0 from y.property,
    map_zero,LinearMap.zero_apply,map_zero,twist_zero,zero_add]

theorem boundary_left (e : p+q=t) {x : A.c.X p} (hx : x ∈ boundaries A.c p)
    (y : cycles A.c q) : A.m e x y.val ∈ boundaries A.c t := by
  obtain ⟨l,rfl⟩ : ∃ l : ℤ,p=l+1 := ⟨p-1,by omega⟩
  obtain ⟨rfl⟩ : l+q+1=t := by omega
  obtain ⟨z,rfl⟩ := (boundary_at _).mp hx
  apply (boundary_at _).mpr
  refine ⟨A.m rfl z y.val,?_⟩
  rw [A.leibniz,show A.c.d q y.val = 0 from y.property,map_zero,twist_zero,add_zero]

theorem boundary_right (e : p+q=t) (x : cycles A.c p)
    {y : A.c.X q} (hy : y ∈ boundaries A.c q) : A.m e x.val y ∈ boundaries A.c t := by
  obtain ⟨l,rfl⟩ : ∃ l : ℤ,q=l+1 := ⟨q-1,by omega⟩
  obtain ⟨rfl⟩ : p+l+1=t := by omega
  obtain ⟨z,rfl⟩ := (boundary_at _).mp hy
  apply (boundary_at _).mpr
  refine ⟨twist p (A.m rfl x.val z),?_⟩
  rw [twist_map,A.leibniz,show A.c.d p x.val = 0 from x.property,map_zero,
    LinearMap.zero_apply,zero_add]
  unfold twist
  split <;> simp

def classMul (x : H A.c p) (y : H A.c q) : H A.c (p+q) :=
  cls A.c (p+q) (A.cycleMul rfl (pick _ _ x) (pick _ _ y))

theorem classMul_cls (x : cycles A.c p) (y : cycles A.c q) :
    A.classMul (cls A.c p x) (cls A.c q y) = cls A.c (p+q) (A.cycleMul rfl x y) := by
  apply congr_two (A.cycleMul rfl) _ _ (cls_pick (cls A.c p x)) (cls_pick (cls A.c q y))
  · intro a a' b h
    have e := A.boundary_left rfl h b
    rwa [map_sub,LinearMap.sub_apply] at e
  · intro a b b' h
    have e := A.boundary_right rfl a h
    rwa [map_sub] at e

#print axioms cycleMul
#print axioms classMul_cls
end
end HigherReconstruction.DiagonalDGA.Algebra
