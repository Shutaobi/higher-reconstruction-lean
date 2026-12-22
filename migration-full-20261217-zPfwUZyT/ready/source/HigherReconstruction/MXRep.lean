import HigherReconstruction.D5GeoParityEquiv
import HigherReconstruction.KEBack
import HigherReconstruction.MVCover
import HigherReconstruction.MWFrame
import HigherReconstruction.MRFree

/-!
# Stable endomorphisms for the distinguished representatives

Each object uses the finite MF chosen for its image by the original
embedding. Its representation is the module coker(d₁) itself, with
the same R-action. Compute H⁰ using this factorization and the actual
object mark, then replace all projective factorizations by the chosen
finite free cover. No auxiliary stable endomorphism isomorphism.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.Orlov
open PointRecovery.Morita DiagonalRight DiagonalRect
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity HHPrimitive
open HigherReconstruction.Periodic
universe u
set_option maxHeartbeats 2400000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 170000
variable {S R K : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [Algebra K S] [Algebra K R] {h : Hyp S R}
    {Y : Cat.World.{u,u+1} K}
    {Γ : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
    (p : Orlov h Y Γ) (image : ExactImage R Y.G Γ)
    {M : Type u} [AddCommGroup M] [Module S M] [Module R M] [Module K M]
    [IsScalarTower S R M] [IsScalarTower K R M] [IsScalarTower K S M]
    [Module.Finite R M] {m n : ℕ} {F : MF S h.w m n}
    (U : Frame F M) {y : Y.O} (a : Y.G.Iso y (Γ M) 0) (c : Support.Cover R M)

def endFromFrame : Y.G.space K y y 0 ≃ₗ[K] c.stable := by
  let b : Y.G.Iso (Γ M) y 0 := a.back0
  let q := Cat.DG.Interval.across Y.B b (p.atModule U image)
  let t := (q.equiv 0).trans (Y.B.cohom y y 0)
  let s := (Roll.classesE K F (i:=0) rfl).equiv (U.even K).classes
  exact t.symm.trans (s.trans (c.toCover K))

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.Orlov
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open Characteristic.K.HExt.Polar
open Periodic FiniteQuotient
set_option maxRecDepth 14500
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 270000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I] {E : Equation k I R}
  {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ)

local notation "P₀" => BRTV.Fibre.ofEquiv E.coords
local notation "S₄" => MvPowerSeries I k

def probe (y : Y.O) : (BRTV.free E.F).Obj := (p.actual_cover y).choose
def literal (y : Y.O) : BRTV.Coh R := (P₀).cokernel (p.probe y)

def assigned (y : Y.O) : Y.G.Iso y (Γ (p.literal y).M) 0 :=
  (p.actual_cover y).choose_spec.some

def rep : Cat.Rep k R Y.O where
  T y := (p.literal y).M
  vec y := Module.compHom _ (algebraMap k R)
  tower y := by
    letI : Module k (p.literal y).M := Module.compHom _ (algebraMap k R)
    exact IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  freeCover y := Support.cover R (p.literal y).M

def stable (image : ExactImage R Y.G Γ) : p.rep.StableEnd Y.G := by
  intro y
  letI := ambientAlgebra E
  letI := tower E
  let V := p.probe y
  let U := originalFrame (hyp E) V
  letI : Module R (Fold.cok V) := modR (hyp E) V
  letI : Module.Finite R (Fold.cok V) := finR (hyp E) V
  letI : Module k (Fold.cok V) := Module.compHom _ (algebraMap k R)
  letI : IsScalarTower k R (Fold.cok V) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower S₄ R (Fold.cok V) :=
    IsScalarTower.of_algebraMap_smul (act_eq (hyp E) (Fold.killed V))
  letI : IsScalarTower k S₄ (Fold.cok V) := by
    apply IsScalarTower.of_algebraMap_smul
    intro a x
    calc
      _ = (algebraMap S₄ R (algebraMap k S₄ a)) • x :=
        (IsScalarTower.algebraMap_smul R _ x).symm
      _ = (algebraMap k R a) • x :=
        congrArg (· • x) (IsScalarTower.algebraMap_apply k S₄ R a).symm
      _ = _ := IsScalarTower.algebraMap_smul R a x
  exact p.source.endFromFrame image U (p.assigned y) (p.rep.freeCover y)

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.Orlov.endFromFrame
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.probe
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.literal
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.assigned
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.rep
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.stable
