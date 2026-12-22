import HigherReconstruction.HRFormsDRCritical

/-! D–R 2.2 with only the external coordinate read formula. No identification
of the external map or equality of simplicial maps enters as a hypothesis. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 690000
set_option synthInstance.maxHeartbeats 140000
set_option Elab.async false

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
namespace Stage
namespace Shift.DR.FixedRoof
variable {M : ℤ} {j l : Side} {R : Module.End k (Arrays P)}

open Shift.Homogeneous.Simplex
open Simplicial

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {A : Star.Analytic K k}



/-- Predicate for the externally described DGH map in coordinates. A finite
presentation is allowed to depend on *all* of n, x and m. -/
def Reads (o : Weight.Labels I) (T : Series P W) (hs : Swap T)
    (g : Map (polyMC k o W) (hochMC P W)) : Prop :=
  ∀ (n : ℕ) (x : (polyMC k o W).obj n) (m : ℕ),
    ∃ l : ℕ, ∃ v : Fin l → ZeroSeed k I W n,
      Pieces.Matches o x.val m n v ∧
      (hochOps P W).showCut (((hochOps P W).completed n (g.app n x).val).val m) =
        Pieces.readTable T hs v m

theorem maps_equal {X Y : SetData} {f g : Map X Y}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have q : f.app = g.app := funext fun n => funext (h n)
  cases f
  cases g
  cases q
  rfl

/-- Local equality in the ungraded displays at each cut suffices to
identify the entire simplicial structure map, not just its class. -/
theorem reads_iff {T : Series P W} {hs : Swap T} {hc : Core T o}
    (q : TensorTest T hs hc) (g : Map (polyMC k o W) (hochMC P W)) :
    Reads o T hs g ↔ g = mcMap o T hs hc := by
  constructor
  · intro h
    apply maps_equal
    intro n x
    apply Subtype.ext
    apply ((hochOps P W).completed n).injective
    apply Subtype.ext
    funext m
    obtain ⟨j,v,hv,e⟩ := h n x m
    apply visible_cut (hochOps P W) n m
    exact e.trans (q.allInputs n m j x.val v hv).symm
  · rintro rfl n x m
    obtain ⟨l,v,hv,hq⟩ := q.canonical n x m
    exact ⟨l,v,hv,(hq _).mpr rfl⟩

/-- The angular instance of D–R 2.2 stated without using our mcMap:
the induced weak equivalence is identified by its Taylor evaluations. -/
def DRByFormula (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (hw : 1<W) : Prop :=
  ∀ c : AngularCertificate A o P hw,
    ∃ g : Map (polyMC k o W) (hochMC P W),
      Reads o ((Cubic.selected A o P).flow hw) c.swap g ∧ Whitehead.Weak g

theorem by_formula_iff (hw : 1<W) :
    DRByFormula A o P hw ↔ AngularOnly A o P hw := by
  constructor
  · intro dr c q
    obtain ⟨g,formula,weak⟩ := dr c
    rw [(reads_iff q g).mp formula] at weak
    exact weak
  · intro dr c
    let T := (Cubic.selected A o P).flow hw
    have q := tensor_test T c.swap c.core
    exact ⟨mcMap o T c.swap c.core, (reads_iff q _).mpr rfl, dr c q⟩

theorem weak_formula_A5 (hw : 1<W) (a : Configuration.A5 A o P)
    (dr : DRByFormula A o P hw) :
    Whitehead.Weak (angularMC A o P hw ((seven_iff_A5 A o P).mpr a)) :=
  angular_weak_A5 hw a ((by_formula_iff hw).mp dr)

#print axioms Reads
#print axioms maps_equal
#print axioms reads_iff
#print axioms by_formula_iff
#print axioms weak_formula_A5
end Shift.DR.FixedRoof
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
