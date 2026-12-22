import HigherReconstruction.KWUnits
/-! Apply the checked active-slot dictionary to the two original
transferred finite presentations, using the same shifted basis, the
same strict unit labels, and the same raw dg comparison. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalEnriched DiagonalTower
open scoped Classical
universe u v w z a
variable {k : Type u} [Field k] {A : Type w} {O : Type z} {N : ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 5100
open ActiveRows

variable {M : Category.{u,u,v} k} {H : Incidence A O}
    {e t : O} {L : Layout O N} {forgetShift : O → O} {g : A → ℤ}
    {V : Type*} {a : V → ℤ} {unit : O → A}
    (R : ChosenGenerator k A V N H t)
    (v : R.Valid L forgetShift e g a) (ρ : O → M.Obj) (X₂ X₃ : M.Obj)
    {D : FourBases M (four M (ρ t) (ρ e) X₂ X₃)}
    (Z : MapRows (L:=L) (H:=H) R.base R.cells.twist D g)

def ChosenGenerator.returnT
    (U : Mark L unit t 0 R.cells.t) (f : Z.Carries U v.incidence.unitT) :
    SignedRetract Z.render.rectifier M (ρ t) X₂ R.base
      (R.cells.twist 0) (R.cells.twist 2) R.cells.inT R.cells.outT R.cells.homT R.cells.t :=
  (Z.readAt v.incidence.tIn v.incidence.tOut v.incidence.tHom v.incidence.unitT
    v.thick.t_epi.1 v.thick.t_epi.2.1 U f).signed

def ChosenGenerator.returnE
    (U : Mark L unit e 1 R.cells.e) (f : Z.Carries U v.incidence.unitE) :
    SignedRetract Z.render.rectifier M (ρ e) X₃ R.base
      (R.cells.twist 1) (R.cells.twist 3) R.cells.inE R.cells.outE R.cells.homE R.cells.e :=
  (Z.readAt v.incidence.eIn v.incidence.eOut v.incidence.eHom v.incidence.unitE
    v.thick.e_epi.1 v.thick.e_epi.2.1 U f).signed

theorem ChosenGenerator.active_hulls
    (l₂ : OrderedCells M (ρ e) (((L.active 2).sort (· ≤ ·)).map (ρ ∘ L.atSlot 2)) X₂)
    (l₃ : OrderedCells M (ρ t) (((L.active 3).sort (· ≤ ·)).map (ρ ∘ L.atSlot 3)) X₃)
    (U : Mark L unit t 0 R.cells.t) (f : Z.Carries U v.incidence.unitT)
    (W : Mark L unit e 1 R.cells.e) (b : Z.Carries W v.incidence.unitE) :
    M.dg.Hull (ρ e) (ρ t) ∧ M.dg.Hull (ρ t) (ρ e) :=
  R.signed_hulls v ρ X₂ X₃ l₂ l₃ (Z:=Z.render.rectifier)
    (R.returnT v ρ X₂ X₃ Z U f) (R.returnE v ρ X₂ X₃ Z W b)

#print axioms ChosenGenerator.returnT
#print axioms ChosenGenerator.returnE
#print axioms ChosenGenerator.active_hulls
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
