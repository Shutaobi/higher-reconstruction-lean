import HigherReconstruction.DiagonalSelectedTwSum
/-! A two-sided graded shift suffices. Its chosen down arrow need not
have an inverse as a map of cochains; the inverse is used only in H. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched
open DiagonalClasses (cycles cls cls_eq cls_pick pick exacts)
universe u v w
variable {k : Type u} [Field k] {D : Type w} {L : Table.{u,v,w} k D}
    {U Z T : D}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000

structure Down (L : Table.{u,v,w} k D) (Z U : D) where
  e : L.ZMap Z U (-1)
  inv : L.Hom U Z 1
  left : L.comp (show (1:ℤ)+ -1=0 by decide) inv (cls (L.hom Z U) (-1) e) = L.ident Z
  right : L.comp (show (-1:ℤ)+1=0 by decide) (cls (L.hom Z U) (-1) e) inv = L.ident U

namespace Down
variable (s : Down L Z U)

theorem available (h : L.Shift Z U (-1)) : Nonempty (Down L Z U) := by
  obtain ⟨x,y,hx,hy⟩ := h
  refine ⟨pick (L.hom Z U) (-1) x,y,?_,?_⟩
  · rwa [cls_pick]
  · rwa [cls_pick]

def lower (T : D) (n : ℤ) : (L.hom T Z).X (n+1) →ₗ[k] (L.hom T U).X n :=
  L.m (show -1+(n+1)=n by omega) s.e.val

theorem anti (n : ℤ) (a : (L.hom T Z).X (n+1)) :
    (L.hom T U).d n (s.lower T n a) = -s.lower T (n+1) ((L.hom T Z).d (n+1) a) := by
  rw [lower,L.leibniz,show (L.hom Z U).d (-1) s.e.val = 0 from s.e.property,
    map_zero,LinearMap.zero_apply,zero_add]
  rfl

theorem leftH (n : ℤ) (x : L.Hom T Z (n+1)) :
    L.comp (add_comm 1 n) s.inv
      (L.comp (show -1+(n+1)=n by omega) (cls (L.hom Z U) (-1) s.e) x) = x := by
  rw [← L.reassocH (show (1:ℤ)+ -1=0 by decide) (zero_add (n+1))
    (show -1+(n+1)=n by omega) (add_comm 1 n),s.left,(unitH x).1]

theorem rightH (n : ℤ) (x : L.Hom T U n) :
    L.comp (show -1+(n+1)=n by omega) (cls (L.hom Z U) (-1) s.e)
      (L.comp (add_comm 1 n) s.inv x) = x := by
  rw [← L.reassocH (show (-1:ℤ)+1=0 by decide) (zero_add n)
    (add_comm 1 n) (show -1+(n+1)=n by omega),s.right,(unitH x).1]

theorem detect (n : ℤ) (a : (L.hom T Z).X (n+1+1))
    (ha : (L.hom T Z).d (n+1+1) a = 0)
    (h : ∃ t, (L.hom T U).d n t = s.lower T (n+1) a) :
    ∃ t, (L.hom T Z).d (n+1) t = a := by
  let a₀ : L.ZMap T Z (n+1+1) := ⟨a,ha⟩
  have hz : L.comp (show -1+(n+1+1)=n+1 by omega) (cls (L.hom Z U) (-1) s.e) (cls (L.hom T Z) (n+1+1) a₀) =
      L.comp (show -1+(n+1+1)=n+1 by omega) (cls (L.hom Z U) (-1) s.e)
        (cls (L.hom T Z) (n+1+1) (0 : L.ZMap T Z (n+1+1))) := by
    rw [L.comp_cls,L.comp_cls,cls_eq,boundary_at]
    change ∃ t, (L.hom T U).d n t = s.lower T (n+1) a - s.lower T (n+1) 0
    rwa [map_zero,sub_zero]
  have e := congrArg (L.comp (add_comm 1 (n+1)) s.inv) hz
  rw [s.leftH,s.leftH,cls_eq,boundary_at] at e
  change ∃ t, (L.hom T Z).d (n+1) t = a - 0 at e
  rwa [sub_zero] at e

theorem lift (n : ℤ) (b : (L.hom T U).X (n+1))
    (hb : (L.hom T U).d (n+1) b = 0) :
    ∃ x : (L.hom T Z).X (n+1+1), (L.hom T Z).d (n+1+1) x = 0 ∧
    ∃ u, (L.hom T U).d n u + s.lower T (n+1) x = b := by
  let c : L.ZMap T U (n+1) := ⟨b,hb⟩
  let z := pick (L.hom T Z) (n+1+1) (L.comp (add_comm 1 (n+1)) s.inv (cls (L.hom T U) (n+1) c))
  have r : cls (L.hom T U) (n+1) c = L.comp (show -1+(n+1+1)=n+1 by omega) (cls (L.hom Z U) (-1) s.e) (cls (L.hom T Z) (n+1+1) z) :=
    by rw [show cls (L.hom T Z) (n+1+1) z = _ from cls_pick _,s.rightH]
  rw [L.comp_cls,cls_eq,boundary_at] at r
  obtain ⟨u,hu⟩ := r
  refine ⟨z.val,z.property,u,?_⟩
  change (L.hom T U).d n u = b - s.lower T (n+1) z.val at hu
  rw [hu,sub_add_cancel]

/-- Every pair satisfying the lowered cone equations splits off a boundary.
The minus sign in anti is the shift of the *whole* tail differential. -/
theorem solve (n : ℤ) (b : (L.hom T U).X (n+1)) (a : (L.hom T Z).X (n+1+1+1))
    (ha : (L.hom T Z).d (n+1+1+1) a = 0)
    (e : (L.hom T U).d (n+1) b + s.lower T (n+1+1) a = 0) :
    ∃ (u : (L.hom T U).X n) (x : (L.hom T Z).X (n+1+1)),
      (L.hom T U).d n u + s.lower T (n+1) x = b ∧ (L.hom T Z).d (n+1+1) x = a := by
  obtain ⟨v,hv⟩ := s.detect (n+1) a ha ⟨-b,by
    rw [map_neg]; exact (eq_neg_of_add_eq_zero_right e).symm⟩
  obtain ⟨z,hz,u,hu⟩ := s.lift n (b - s.lower T (n+1) v)
    (by rw [map_sub,s.anti,hv,sub_neg_eq_add,e])
  exact ⟨u,z+v,by rw [map_add,← add_assoc,hu,sub_add_cancel],by rw [map_add,hz,hv,zero_add]⟩

#print axioms available
#print axioms lower
#print axioms solve
end Down
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
