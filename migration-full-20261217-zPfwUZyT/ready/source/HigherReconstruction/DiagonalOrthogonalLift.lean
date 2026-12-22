import HigherReconstruction.DiagonalOrthogonalSolution

/-!
# Lifting through a quasi-isomorphism and backward invariance of presentation

Acyclicity is only needed at Y for the existence of the homotopy square.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}


theorem Acyclic.fillZero (h : Acyclic C) (z : C.X 0) (hz : C.d 0 z = 0) :
    ∃ v : C.X (-1), C.d (-1) v = z := by
  have e := h (-1)
  change ∀ x : C.X 0, C.d 0 x = 0 → ∃ v : C.X (-1), C.d (-1) v = x at e
  exact e z hz

theorem Orthogonal.solve (h : Orthogonal Y P) (r : Natural P N) (p : Natural M N)
    (hp : Quasi (p.atObj Y)) : Nonempty (Solution r p) := by
  have ac := h (coneOf p) (acyclic_cone _ hp)
  obtain ⟨v,hv⟩ := Acyclic.fillZero ac (closedMap ((Cells.fst p).comp r)) (closed_d _)
  exact ⟨Solution.ofNull v hv⟩

def Solution.homotopy {r : Natural P N} {p : Natural M N} (s : Solution r p) (X : Q.Obj) :
    Homotopy (r.atObj X) ((p.atObj X).comp (s.lift.atObj X)) where
  H := s.H X
  eqn := s.eqn X

theorem Presented.back (h : Presented Y N) (p : Natural M N) (hp : p.QuasiIso) :
    Presented Y M := by
  obtain ⟨P,hP,r,hr⟩ := h
  obtain ⟨s⟩ := hP.solve r p (hp Y)
  exact ⟨P,hP,s.lift,fun X => (hp X).cancel ((hr X).of_homotopy (s.homotopy X))⟩

#print axioms Orthogonal.solve
#print axioms Presented.back
end
end HigherReconstruction.DiagonalEnriched
