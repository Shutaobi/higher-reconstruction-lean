import HigherReconstruction.DiagonalCohomology

/-! A genuine degree-minus-one boundary between two natural right-module
maps gives equal precomposition maps on classes of closed cochains.
The degree-zero transport is explicit because the Hom indices are ℤ. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched

open DiagonalRight DiagonalTower DiagonalWeights DiagonalClasses
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
  {P N J : ModuleR Q}

private theorem times_diff_degree_transport {m n s t : ℤ}
    (e : n+(m+1)=t) (e' : n+s=t) (hs : m+1=s)
    (z : (maps N J).X n) (v : (maps P N).X m) :
    times e z ((maps P N).d m v) =
      times e' z (atD (maps P N) m s hs v) := by
  subst s
  rfl

theorem before_cls_eq_of_native_homotopy (r s : Natural P N)
    (v : (maps P N).X (-1))
    (hv : atD (maps P N) (-1) 0 (by omega) v = closedMap r - closedMap s)
    (m : ℤ) (z : cycles (maps N J) m) :
    cls (maps P J) m (onCycles (before r J) m z) =
      cls (maps P J) m (onCycles (before s J) m z) := by
  obtain ⟨q,rfl⟩ : ∃ q : ℤ, m=q+1 := ⟨m-1,by omega⟩
  apply (cls_eq _ _).mpr
  rw [boundary_at]
  let e : (q+1)+(-1)=q := by omega
  let a := times e z.val v
  have hz : (maps N J).d (q+1) z.val = 0 := z.property
  have hd := times_d e z.val v
  rw [hz,zero_times,zero_add] at hd
  have hδ :
      (maps P J).d q a =
        twist (q+1) (times (add_zero (q+1)) z.val (closedMap r - closedMap s)) := by
    refine hd.trans (congrArg (twist (q+1)) ?_)
    rw [← hv]
    exact times_diff_degree_transport _ (add_zero (q+1)) (by omega) z.val v
  refine ⟨twist (q+1) a,?_⟩
  calc
    (maps P J).d q (twist (q+1) a) = twist (q+1) ((maps P J).d q a) :=
      twist_map ((maps P J).d q) (q+1) a
    _ = times (add_zero (q+1)) z.val (closedMap r - closedMap s) := by
      rw [hδ]
      by_cases he : (q+1)%2=0 <;> simp [twist,he]
    _ = times (add_zero (q+1)) z.val (closedMap r) -
        times (add_zero (q+1)) z.val (closedMap s) := times_sub _ _ _ _
    _ = _ := congrArg₂ (· - ·) (before_eq r z.val).symm (before_eq s z.val).symm

#print axioms before_cls_eq_of_native_homotopy
end HigherReconstruction.DiagonalEnriched
