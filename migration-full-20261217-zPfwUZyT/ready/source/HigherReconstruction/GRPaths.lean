import HigherReconstruction.GRGraph

/-!
# Every path in the actual subquiver, including the empty ones
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

variable {I' J' : Type u} (r : GradedQuiver I' J')
namespace Relabel
variable {q e r} (L : Relabel q e r)

theorem avoids (i : I') (w : List J') : ¬Path.Hit q e (L.v i) (w.map L.a) := by
  rintro (hi|⟨b,hb,he⟩)
  · exact L.vertex _ hi
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    exact (L.arrow x).2 he

def forward (p : r.Path) : q.Miss e :=
  ⟨⟨L.v p.start,p.arrows.map L.a,(L.composable _ _).mpr p.valid⟩,
      L.avoids _ _⟩

theorem injective : Function.Injective L.forward := by
  rintro ⟨v,s,h⟩ ⟨w,t,g⟩ eq
  have hv : L.v v = L.v w := congrArg (fun p : q.Miss e => p.val.start) eq
  have hs : s.map L.a = t.map L.a := congrArg (fun p : q.Miss e => p.val.arrows) eq
  have h₁ := L.vinj hv
  have h₂ := List.map_injective_iff.mpr L.ainj hs
  subst_vars;rfl

theorem surjective : Function.Surjective L.forward := by
  rintro ⟨⟨v,s,h⟩,hn⟩
  have hv : v ≠ e := fun he => hn (Or.inl he)
  have hs : Good (survives q e) s := by
    by_cases he : s=[]
    · subst s;exact good_nil _
    · exact (good_not_visit q e ⟨v,s,h⟩ he).mpr hn
  obtain ⟨w,rfl⟩ := (L.vrange v).mp hv
  obtain ⟨t,rfl⟩ := (L.lifts_word s).mp hs
  exact ⟨⟨w,t,(L.composable _ _).mp h⟩,rfl⟩

def paths : r.Path ≃ q.Miss e := Equiv.ofBijective L.forward ⟨L.injective,L.surjective⟩

def transport (k : Type u) [Field k] : (q.Miss e → k) ≃ₗ[k] (r.Path → k) where
  toFun f p := f (L.paths p)
  invFun g p := g (L.paths.symm p)
  left_inv f := funext fun p => congrArg f (L.paths.apply_symm_apply p)
  right_inv g := funext fun p => congrArg g (L.paths.symm_apply_apply p)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem transport_at (f : q.Miss e → k) (p : r.Path) :
    L.transport k f p = f (L.forward p) := rfl

theorem transport_atom (i : I') (w : List J') :
    L.transport k (atom q e k (L.v i) (w.map L.a)) =
      fun p => if p.start=i ∧ p.arrows=w then 1 else 0 := by
  funext p
  change (if L.v p.start=L.v i ∧ p.arrows.map L.a=w.map L.a then (1:k) else 0) = _
  simp only [L.vinj.eq_iff,(List.map_injective_iff.mpr L.ainj).eq_iff]

#print axioms paths
#print axioms transport
#print axioms transport_atom
end Relabel
end HigherReconstruction.PCDual.GZ
