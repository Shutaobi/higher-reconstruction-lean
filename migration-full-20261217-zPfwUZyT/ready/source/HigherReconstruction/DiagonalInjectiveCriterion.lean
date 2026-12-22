import HigherReconstruction.DiagonalOrthogonal
import HigherReconstruction.DiagonalEnrichedBoundaries

/-! # Acyclic-source criterion for the actual K-injectivity predicate -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}

def RightOrthogonal (J : ModuleR Q) : Prop :=
  ∀ P : ModuleR Q, (∀ X, Acyclic (P.c X)) → Acyclic (maps P J)

theorem quasi_before_of_cone (f : Natural M N) (h : Acyclic (maps (coneOf f) J)) :
    Quasi (before f J) := by
  constructor
  · intro n y hy
    obtain ⟨z,hz⟩ := h (n+1) (Cells.join f J (n+1) (0,y)) (by
      rw [Cells.join_d,hy,map_zero,map_zero,twist_zero,sub_zero]
      exact map_zero (Cells.join f J (n+1+1)))
    obtain ⟨⟨a,b⟩,rfl⟩ := (Cells.join_bij f J n).2 z
    rw [Cells.join_d] at hz
    have eqn := (Cells.join_bij f J (n+1)).1 hz
    have ha : (maps N J).d (n+1) a = 0 := congrArg Prod.fst eqn
    have hb : (maps M J).d n b - twist (n+1) ((before f J).app (n+1) a) = y :=
      congrArg Prod.snd eqn
    exact ⟨-twist (n+1) a,by rw [map_neg,twist_map,ha,twist_zero,neg_zero],b,by
      rw [map_neg,twist_map,add_comm _ ((maps M J).d n b),← sub_eq_add_neg,hb]⟩
  · intro n
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
    rintro x hx ⟨w,hw⟩
    obtain ⟨z,hz⟩ := h (m+1) (Cells.join f J (m+1) (x,twist (m+1+1) w)) (by
      rw [Cells.join_d,hx,twist_map,hw,sub_self]
      exact map_zero (Cells.join f J (m+1+1)))
    obtain ⟨⟨a,b⟩,rfl⟩ := (Cells.join_bij f J m).2 z
    rw [Cells.join_d] at hz
    exact ⟨a,congrArg Prod.fst ((Cells.join_bij f J (m+1)).1 hz)⟩

theorem RightOrthogonal.injective (h : RightOrthogonal J) : KInjective J :=
  fun _ _ f hf => quasi_before_of_cone f (h _ (fun X => acyclic_cone _ (hf X)))

theorem RightOrthogonal.from_contraction
    (h : ∀ P : ModuleR Q, (∀ X, Acyclic (P.c X)) → one P ∈ boundaries (maps P P) 0) :
    RightOrthogonal J := by
  intro P hp n z hz
  have he := times_boundary (add_zero (n+1)) hz (h P hp)
  rw [times_one] at he
  exact (boundary_at _).mp he

#print axioms RightOrthogonal.injective
#print axioms RightOrthogonal.from_contraction
end
end HigherReconstruction.DiagonalEnriched
