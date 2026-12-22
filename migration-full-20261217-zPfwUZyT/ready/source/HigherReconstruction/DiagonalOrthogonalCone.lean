import HigherReconstruction.DiagonalOrthogonalLift
import HigherReconstruction.DiagonalConeMatrix

/-!
# Lifting a mapping cone to orthogonal presentations

The off-diagonal homotopy is part of the chain map. The original
square commutes only up to that homotopy.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}

variable {T : ModuleR Q}

def Solution.square (f : Natural M N) (p : Natural P M) (q₀ : Natural T N)
    (s : Solution (f.comp p) q₀) : Natural (coneOf s.lift) (coneOf f) where
  atObj X := {
    app n := (((q₀.atObj X).app n).comp (LinearMap.fst _ _ _) -
      (s.H X n).comp (LinearMap.snd _ _ _)).prod
      (((p.atObj X).app (n+1)).comp (LinearMap.snd _ _ _))
    comm n x := by
      apply Prod.ext
      · change (N.c X).d n ((q₀.atObj X).app n x.1 - s.H X n x.2) +
          (f.atObj X).app (n+1) ((p.atObj X).app (n+1) x.2) =
          (q₀.atObj X).app (n+1) ((T.c X).d n x.1 + (s.lift.atObj X).app (n+1) x.2) -
            s.H X (n+1) (-(P.c X).d (n+1) x.2)
        have h := s.eqn X n x.2
        change (f.atObj X).app (n+1) ((p.atObj X).app (n+1) x.2) - _ = _ at h
        rw [sub_eq_iff_eq_add] at h
        rw [map_sub,map_add,map_neg,(q₀.atObj X).comm,h]
        abel
      · change -(M.c X).d (n+1) ((p.atObj X).app (n+1) x.2) =
          (p.atObj X).app (n+1+1) (-(P.c X).d (n+1) x.2)
        rw [(p.atObj X).comm,map_neg] }
  natural {X Z} n q t e g x := by
    apply Prod.ext
    · change (q₀.atObj X).app t (T.act n q t e g x.1) -
        s.H X t (P.act (n+1) q (t+1) (shifted e) g x.2) =
        N.act n q t e g ((q₀.atObj Z).app n x.1 - s.H Z n x.2)
      rw [q₀.natural,s.natural,map_sub]
    · exact p.natural _ _ _ (shifted e) g x.2

theorem Presented.cone (hm : Presented Y M) (hn : Presented Y N) (f : Natural M N) :
    Presented Y (coneOf f) := by
  obtain ⟨P,hP,p,hp⟩ := hm
  obtain ⟨T,hT,q₀,hq⟩ := hn
  obtain ⟨s⟩ := hP.solve (f.comp p) q₀ (hq Y)
  refine ⟨coneOf s.lift,hP.cone hT s.lift,s.square f p q₀,?_⟩
  intro X
  refine matrix_quasi (f:=s.lift.atObj X) (g:=f.atObj X)
    (p.atObj X) (q₀.atObj X) ((s.square f p q₀).atObj X) ?_ (fun _ _ => rfl) (hp X) (hq X)
  intro n x
  change ((q₀.atObj X).app n x - s.H X n 0,(p.atObj X).app (n+1) 0) = _
  rw [map_zero,map_zero,sub_zero]

#print axioms Solution.square
#print axioms Presented.cone
end
end HigherReconstruction.DiagonalEnriched
