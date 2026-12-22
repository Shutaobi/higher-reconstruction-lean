import HigherReconstruction.DiagonalConeMapping

/-! The actual right-module cone has its two grade-correct projections
in every universe. No differential statement about the first projection
is used to define these balanced cochains. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalWeights

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {M N : ModuleR Q} (f : Natural M N)

def actualCovariantConeFront : (maps (coneOf f) N).X 0 :=
  ⟨fun X q t e => by
    have h := e.down
    obtain ⟨rfl⟩ : q=t := by omega
    exact LinearMap.fst Λ ((N.c X).X q) ((M.c X).X (q+1)), by
      intro X Y q r s t m a b c e g x
      obtain ⟨rfl⟩ : q=t := by omega
      obtain ⟨rfl⟩ : s=m := by omega
      rfl⟩

def actualCovariantConeBack : (maps (coneOf f) M).X 1 :=
  ⟨fun X q t e => by
    have h := e.down
    obtain ⟨rfl⟩ : q+1=t := by omega
    exact LinearMap.snd Λ ((N.c X).X q) ((M.c X).X (q+1)), by
      intro X Y q r s t m a b c e g x
      obtain ⟨rfl⟩ : q+1=t := by omega
      obtain ⟨rfl⟩ : s+1=m := by omega
      rfl⟩

theorem actualCovariantConeFront_at (X : Q.Obj) (q : ℤ) (x : ((coneOf f).c X).X q) :
    (actualCovariantConeFront f).val X q q ⟨zero_add q⟩ x = x.1 := rfl

theorem actualCovariantConeBack_at (X : Q.Obj) (q : ℤ) (x : ((coneOf f).c X).X q) :
    (actualCovariantConeBack f).val X q (q+1) ⟨by omega⟩ x = x.2 := rfl

#print axioms actualCovariantConeFront_at
#print axioms actualCovariantConeBack_at
end HigherReconstruction.DiagonalEnriched
