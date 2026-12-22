import HigherReconstruction.HHBarCharActualCovariantConeGradedMaps
import HigherReconstruction.HHBarCharActualCovariantConeSecondCell

/-! The signed second equation for the covariant cone comparison,
on the same native graded split. No first-row or chain claim here. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalWeights

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {P M N : ModuleR Q} (f : Natural M N)

theorem actualCovariantConeSplit_second_comm (m : ℤ) (z : (maps P (coneOf f)).X m) :
    (actualCovariantConeSplit f (m+1) ((maps P (coneOf f)).d m z)).2 =
      -((maps P M).d (m+1) (actualCovariantConeSplit f m z).2) := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : m+q+1+1=t := by omega
  let s := m+q
  let e₀ : m+q=s := rfl
  let e₁ := shifted e₀
  let e' : m+(q+1)=s+1 := by omega
  let y := (P.c X).d q x
  let b : (maps P M).X (m+1) := (actualCovariantConeSplit f m z).2
  let dz := (maps P (coneOf f)).d m z
  let u₀ : (M.c X).X (s+1) := (z.val X q s ⟨e₀⟩ x).2
  let u₁ : (M.c X).X (s+1+1) := (z.val X (q+1) (s+1) ⟨e'⟩ y).2
  have h₀ : b.val X q (s+1) ⟨e₁⟩ x = u₀ :=
    actualCovariantConeSplit_second f z X e₀ x
  have h₁ : b.val X (q+1) (s+1+1) ⟨shifted e'⟩ y = u₁ :=
    actualCovariantConeSplit_second f z X e' y
  have hd : ((maps P M).d (m+1) b).val X q (s+1+1) ⟨shifted e₁⟩ x =
      (M.c X).d (s+1) u₀ - twist (m+1) u₁ :=
    (maps_d b X e₁ x).trans
      (congrArg₂ (fun a c => (M.c X).d (s+1) a - twist (m+1) c) h₀ h₁)
  calc
    _ = (dz.val X q (s+1) ⟨e₁⟩ x).2 := actualCovariantConeSplit_second f dz X e₁ x
    _ = -((M.c X).d (s+1) u₀ - twist (m+1) u₁) := actualCovariantCone_second_boundary f z X e₀ x
    _ = _ := congrArg (fun a : (M.c X).X (s+1+1) => -a) hd.symm

#print axioms actualCovariantConeSplit_second_comm
end HigherReconstruction.DiagonalEnriched
