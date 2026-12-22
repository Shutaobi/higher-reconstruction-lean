import HigherReconstruction.KYCarries
/-! The marked dg basis is picked on exactly the two points carried
by the two individual roofs, together with the two ordered cells. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.PointedRoof
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet
open ContactDescent.Small.SelectedCells ContactDescent.Small.SelectedCells.ActiveRows
universe u w w' a b z
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 170000
variable {k : Type u} [Field k] {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {S : Singularity k R} {S' : Singularity k R'}
    {M : Category.{u,u,u+1} k}

variable [CharZero k] {I I' : Type u} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  {A : Split k I J} {B : Split k I' J'}
  {a : R ≃ₐ[k] Hyp A.potential} {a' : R' ≃ₐ[k] Hyp B.potential}


variable {O : Type z} {C : Type a} {V : Type b} {N : ℕ} {H : Incidence C O}
    {L : Layout O N} {fgt : O → O} {g : C → ℤ} {d : V → ℤ} {unit : O → C} {e t : O}
    (P : ChosenGenerator k C V N H t)
    (v : P.Valid L fgt e g d) (ρ : O → M.Obj) (X₂ X₃ : M.Obj)
local notation "D₄" => FourBases.picked M (four M (ρ t) (ρ e) X₂ X₃)

def actual_pair (F : PointedRoof S M (ρ e)) (G : PointedRoof S' M (ρ t))
    (con : M.dg.Pretriangulated)
    (U : Comparison A a S) (V' : Comparison B a' S')
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (left : OrderedCells M (ρ e) (((L.active 2).sort (· ≤ ·)).map (ρ ∘ L.atSlot 2)) X₂)
    (right : OrderedCells M (ρ t) (((L.active 3).sort (· ≤ ·)).map (ρ ∘ L.atSlot 3)) X₃)
    (Z : MapRows (L:=L) (H:=H) P.base P.cells.twist D₄ g)
    (W : Mark L unit t 0 P.cells.t) (B₀ : Mark L unit e 1 P.cells.e)
    (strictT : Z.F [W.key v.incidence.unitT] = (D₄).put 0 0 0 (M.dg.id (ρ t)))
    (strictE : Z.F [B₀.key v.incidence.unitE] = (D₄).put 1 1 0 (M.dg.id (ρ e))) :
    CommonHull S S' := by
  have meet := P.active_hulls v ρ X₂ X₃ Z left right
    W (Z.carried W v.incidence.unitT (G.alive con V' nz') strictT)
    B₀ (Z.carried B₀ v.incidence.unitE (F.alive con U nz) strictE)
  exact F.pair G con meet.1 meet.2 U V' nz nz'

#print axioms actual_pair
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.PointedRoof
end
