import HigherReconstruction.DiagonalAcyclic
import HigherReconstruction.DiagonalConeSigned

/-!
# Left orthogonality to all modules acyclic at Y

This stronger chain-level property need not itself be invariant under
quasi-isomorphism. Its quasi-isomorphic presentations will be used below.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}


def Orthogonal (Y : Q.Obj) (P : ModuleR Q) : Prop :=
  ∀ J : ModuleR Q, Acyclic (J.c Y) → Acyclic (maps P J)

def Presented (Y : Q.Obj) (M : ModuleR Q) : Prop :=
  ∃ (P : ModuleR Q) (_ : Orthogonal Y P) (p : Natural P M), p.QuasiIso

theorem Orthogonal.presented (h : Orthogonal Y P) : Presented Y P :=
  ⟨P,h,Natural.id P,Natural.Iso.quasi (fun _ _ => Function.bijective_id)⟩

theorem Presented.forward (h : Presented Y M) (f : Natural M N) (hf : f.QuasiIso) :
    Presented Y N := by
  obtain ⟨P,hP,p,hp⟩ := h
  exact ⟨P,hP,f.comp p,fun X => (hf X).comp (hp X)⟩

theorem acyclic_maps_cone (f : Natural M N) (hm : Acyclic (maps M J))
    (hn : Acyclic (maps N J)) : Acyclic (maps (coneOf f) J) := by
  intro n
  obtain ⟨m,rfl⟩ : ∃ m : ℤ,n=m+1 := ⟨n-1,by omega⟩
  intro z hz
  obtain ⟨⟨u,v⟩,rfl⟩ := (Cells.join_bij f J (m+1)).2 z
  rw [Cells.join_d,← map_zero (Cells.join f J (m+1+1))] at hz
  have h := (Cells.join_bij f J (m+1+1)).1 hz
  have hu : (maps N J).d (m+1+1) u = 0 := congrArg Prod.fst h
  have hv : (maps M J).d (m+1) v =
      twist (m+1+1) ((before f J).app (m+1+1) u) := sub_eq_zero.mp (congrArg Prod.snd h)
  obtain ⟨a,rfl⟩ := hn (m+1) u hu
  obtain ⟨b,hb⟩ := hm m (v + twist (m+1) ((before f J).app (m+1) a)) (by
    rw [map_add,hv,twist_map,(before f J).comm,twist_succ (m+1),neg_add_cancel])
  exact ⟨Cells.join f J m (a,b),by rw [Cells.join_d,hb,add_sub_cancel_right]⟩

theorem Orthogonal.cone (hm : Orthogonal Y M) (hn : Orthogonal Y N) (f : Natural M N) :
    Orthogonal Y (coneOf f) :=
  fun J h => acyclic_maps_cone f (hm J h) (hn J h)

#print axioms Presented.forward
#print axioms Orthogonal.cone
end
end HigherReconstruction.DiagonalEnriched
