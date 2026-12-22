import HigherReconstruction.DiagonalPointRead

/-!
# The residue homomorphism of the primitive H⁰ ring
Neither commutativity of this ring nor arbitrary pre-existing local
structure is presumed.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Corner
open CompletedDiagonalOperators DiagonalWeights DiagonalMixed DiagonalExterior
open ExteriorFiniteBasis FormalDiagonalHessian KoszulExteriorCone
universe u v
variable {A : Type u} [CommRing A] {I : Type v} [DecidableEq I]
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000
open MvPowerSeries FormalSeriesPartial CompletedDiagonalSpecialization DiagonalOrdinary
open Characteristic.K.Axis.MatrixBar
variable {k : Type u} [Field k] [Fintype I] {b : I → P k I} {s : Option I} {U : Set I}
open Characteristic.K.Axis.Hyper
universe w
variable {J : Type w} {T : Finset I} {y w : J → I} {x : ordinary k I}
open Characteristic.K Characteristic.K.Axis DiagonalDGA DiagonalClasses DiagonalTower
variable [Fintype J] [CharZero k] (B : Blocks T b y w)
    (ad : Adapted T b) (d : Shape s (Set.range w) b)
local notation "PR" => (B.ordinaryP ad (fun _ => true))
local notation "CP" => (Characteristic.Corner.Idem.algebra PR)
local notation "ZP" => (cycles (DiagonalDGA.Algebra.c CP) 0)
local notation "HP" => (H0 (CP))
set_option maxHeartbeats 1150000
set_option maxRecDepth 4800

def ev (d : Shape s (Set.range w) b) : HP →+ k :=
  (FirstJet.const k I).comp (readH B ad d)

theorem ev_of (X : HP) (a : k)
    (h : readH B ad d X 1 = algebraMap k (Periodic k) a • (1 : Fock k I)) :
    ev B ad d X = a := by
  change aug (readH B ad d X 1) 0 = a
  rw [h,map_smul,map_one,smul_eq_mul,mul_one]
  exact FirstJet.atom_val a

theorem ev_spec (X : HP) :
    readH B ad d X 1 = algebraMap k (Periodic k) (ev B ad d X) • (1 : Fock k I) := by
  obtain ⟨a,h⟩ := (read_slice B ad d X).scalar
  rw [ev_of B ad d X a h]
  exact h

theorem ev_one : ev B ad d 1 = 1 := by
  apply ev_of
  rw [read_one,red_proj,map_one,one_smul]

theorem ev_mul (X Y : HP) : ev B ad d (X*Y) = ev B ad d X * ev B ad d Y := by
  apply ev_of
  rw [read_mul,Module.End.mul_apply,ev_spec,map_smul,ev_spec,map_mul,smul_smul,mul_comm]

def residue (d : Shape s (Set.range w) b) : HP →+* k where
  toAddMonoidHom := ev B ad d
  map_one' := ev_one B ad d
  map_mul' := ev_mul B ad d

theorem split (a : k) : residue B ad d (H0.base (CP) a) = a := by
  apply ev_of
  rw [read_base,LinearMap.smul_apply,red_proj]

theorem residue_onto : Function.Surjective (residue B ad d) := fun a => ⟨_,split B ad d a⟩

theorem in_kernel {X : HP} (h : residue B ad d X = 0) :
    Trivial s (Set.range w) (readH B ad d X) := by
  refine ⟨read_slice B ad d X,?_⟩
  change ev B ad d X = 0 at h
  rw [ev_spec,h,map_zero,zero_smul]

theorem word (t : List HP) (h : ∀ a ∈ t, residue B ad d a = 0)
    (ht : Fintype.card I + 2 ≤ t.length) : t.prod = 0 := by
  have e (l : List HP) (hl : 0 < l.length) :
      readH B ad d l.prod = (l.map (readH B ad d)).prod := by
    induction l with
    | nil => contradiction
    | cons a l ih =>
      cases l with
      | nil => simp
      | cons b r =>
        rw [List.prod_cons,read_mul,ih (by simp)]
        rfl
  apply read_inj B ad d
  rw [map_zero,e _ (by omega)]
  apply nil_word (s:=s) (U:=Set.range w) _ _ (by rwa [List.length_map])
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact in_kernel B ad d (h x hx)

#print axioms residue
#print axioms split
#print axioms word
end HigherReconstruction.PointRecovery.Corner
end
