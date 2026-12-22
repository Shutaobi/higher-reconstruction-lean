import HigherReconstruction.HHBarCharActualCovariantConeGradedMaps
import HigherReconstruction.HHBarCharActualCovariantConeFirstBoundary
import HigherReconstruction.HHBarCharActualCovariantPostConeRead

/-! The first equation for the native covariant graded split. The
cross-term is the existing postcomposition by the literal cone arrow. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {P M N : ModuleR Q} (f : Natural M N)

theorem actualCovariantConeSplit_first_comm (m : ℤ) (z : (maps P (coneOf f)).X m) :
    (actualCovariantConeSplit f (m+1) ((maps P (coneOf f)).d m z)).1 =
      (maps P N).d m (actualCovariantConeSplit f m z).1 +
        (postLinear P f).app (m+1) (actualCovariantConeSplit f m z).2 := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : m+q+1=t := by omega
  let s := m+q
  let e₀ : m+q=s := rfl
  let e₁ := shifted e₀
  let e' : m+(q+1)=s+1 := by omega
  let y := (P.c X).d q x
  let a : (maps P N).X m := (actualCovariantConeSplit f m z).1
  let b : (maps P M).X (m+1) := (actualCovariantConeSplit f m z).2
  let dz := (maps P (coneOf f)).d m z
  let z₀ : ((coneOf f).c X).X s := z.val X q s ⟨e₀⟩ x
  let z₁ : ((coneOf f).c X).X (s+1) := z.val X (q+1) (s+1) ⟨e'⟩ y
  have ha : a.val X q s ⟨e₀⟩ x = z₀.1 := actualCovariantConeSplit_first f z X e₀ x
  have ha' : a.val X (q+1) (s+1) ⟨e'⟩ y = z₁.1 := actualCovariantConeSplit_first f z X e' y
  have hb : b.val X q (s+1) ⟨e₁⟩ x = z₀.2 := actualCovariantConeSplit_second f z X e₀ x
  have hd : ((maps P N).d m a).val X q (s+1) ⟨e₁⟩ x =
      (N.c X).d s z₀.1 - twist m z₁.1 :=
    (maps_d a X e₀ x).trans
      (congrArg₂ (fun l r => (N.c X).d s l - twist m r) ha ha')
  have hp : ((postLinear P f).app (m+1) b).val X q (s+1) ⟨e₁⟩ x =
      (f.atObj X).app (s+1) z₀.2 :=
    (actualCovariantPostLinear_at f b X e₁ x).trans (congrArg ((f.atObj X).app (s+1)) hb)
  calc
    _ = (dz.val X q (s+1) ⟨e₁⟩ x).1 := actualCovariantConeSplit_first f dz X e₁ x
    _ = (N.c X).d s z₀.1 + (f.atObj X).app (s+1) z₀.2 - twist m z₁.1 :=
      actualCovariantCone_first_boundary f z X e₀ x
    _ = ((N.c X).d s z₀.1 - twist m z₁.1) + (f.atObj X).app (s+1) z₀.2 := by abel
    _ = _ := congrArg₂ (·+·) hd.symm hp.symm

#print axioms actualCovariantConeSplit_first_comm
end HigherReconstruction.DiagonalEnriched
