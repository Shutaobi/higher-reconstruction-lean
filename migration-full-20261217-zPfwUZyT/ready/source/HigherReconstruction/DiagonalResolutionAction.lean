import HigherReconstruction.DiagonalResolutionTransport
import HigherReconstruction.DiagonalActionCycles

/-! # The action of a comparison leg on arbitrary-degree module cycles -/
namespace HigherReconstruction.DiagonalClasses
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n m t : ℤ}

open DiagonalAction DiagonalWeights
namespace Change
variable {X : Q.Obj}

theorem applyCycle_left (e : n+m=t) {z w : cycles (maps M N) n}
    (h : cls (maps M N) n z = cls (maps M N) n w) (x : cycles (M.c X) m) :
    cls (N.c X) t (applyCycle (X := X) e z x) =
      cls (N.c X) t (applyCycle (X := X) e w x) := by
  obtain ⟨r,rfl⟩ : ∃ r : ℤ,n=r+1 := ⟨n-1,by omega⟩
  obtain ⟨rfl⟩ : r+m+1=t := by omega
  obtain ⟨a,ha⟩ := (boundary_at _).mp ((cls_eq _ _).mp h)
  apply (cls_eq _ _).mpr
  rw [boundary_at]
  have hd := maps_d a X (rfl : r+m=r+m) x.val
  rw [ha,show (M.c X).d m x.val =0 from x.property,map_zero,twist_zero,sub_zero] at hd
  exact ⟨a.val X m _ ⟨rfl⟩ x.val,hd.symm⟩

theorem test_composition (z : cycles (maps N J) 0) (y : cycles (M.c X) 0)
    (x : H (maps M N) n) (a : cycles (N.c X) n)
    (ha : onH (test N (M := M) (X := X) y) n x = cls (N.c X) n a) :
    onH (test J (M := M) (X := X) y) n (compose (zero_add n) (cls (maps N J) 0 z) x) =
      cls (J.c X) n (applyCycle (X := X) (zero_add n) z a) := by
  obtain ⟨x,rfl⟩ := (exacts (maps M N) n).mkQ_surjective x
  rw [compose_cls,onH_cls]
  rw [onH_cls] at ha
  refine Eq.trans ?_ (applyCycle_congr (X := X) (zero_add n) z ha)
  exact congrArg (cls (J.c X) n)
    (Subtype.ext (times_at (zero_add n) z.val x.val X (add_zero n) (add_zero n) y.val))

variable (R S : Resolution M)

theorem leg_cycle (z : cycles (maps R.J S.J) 0)
    (hz : cls (maps R.J S.J) 0 z = leg R S) (v : cycles (M.c X) n) :
    cls (S.J.c X) n (applyCycle (X := X) (zero_add n) z (onCycles (R.unit.atObj X) n v))
      = onH (S.unit.atObj X) n (cls (M.c X) n v) := by
  have h := leg_spec R S
  rw [← hz,arrowClass,arrowClass,compose_cls] at h
  rw [onH_cls]
  have hc := applyCycle_left (M := M) (N := S.J) (X := X) (n := 0) (m := n) (t := n)
    (z := cCompose (add_zero 0) z ⟨closedMap R.unit,closed_d _⟩)
    (w := ⟨closedMap S.unit,closed_d _⟩) (zero_add n) h v
  refine Eq.trans ?_ hc
  exact congrArg (cls (S.J.c X) n) (Subtype.ext
    (times_at (add_zero 0) z.val (closedMap R.unit) X (zero_add n) (zero_add n) v.val).symm)

#print axioms applyCycle_left
#print axioms test_composition
#print axioms leg_cycle
end Change
end
end HigherReconstruction.DiagonalClasses
