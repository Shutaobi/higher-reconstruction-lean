import HigherReconstruction.OddRoofAnyOrbit
/-! A bar intertwiner whose *actual logarithm* is positive and lies
in the indicated side gives a prescribed polynomial-form gauge edge. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable {M : ℤ} {j l : Side} {a₀ b₀ : ℕ → Arrays P}
open Gauge
open Finset
variable [CharZero k] {X U : Arrays P}

namespace AnyOrbit
open HigherReconstruction.ContactFormal.BarLog

variable {V : Arrays P}
abbrev Compares (j : Side) (f U V : Arrays P) :=
  (expand f).comp (insertionBar (wt j.parity P.g) U) =
    (insertionBar (wt j.parity P.g) V).comp (expand f)

structure LogWitness (j : Side) (M : ℤ) (f X : Arrays P) : Prop where
  nil : LocallyNilpotent (deviation f)
  pack_eq : pack (wt j.parity P.g) 0 X = logarithm (deviation f) nil
  pos : X ∈ Pos P j M 0

omit [CharZero k] in
theorem gauge_surj (e : LogWitness P j M f X) : Function.Surjective (expand f) := by
  have h : 1+deviation f = expand f := by unfold deviation;abel
  rw [← h]
  exact Series.unipotent_surjective _ e.nil

omit [CharZero k] in
theorem target_square (e : LogWitness P j M f X) (h : Compares P j f U V)
    (sq : (insertionBar (wt j.parity P.g) U).comp (insertionBar (wt j.parity P.g) U) = 0) :
    (insertionBar (wt j.parity P.g) V).comp (insertionBar (wt j.parity P.g) V) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := gauge_surj P e x
  have ee (z : W P) := LinearMap.congr_fun h z
  simp only [LinearMap.comp_apply] at ee
  have s := LinearMap.congr_fun sq v
  rw [LinearMap.comp_apply,LinearMap.zero_apply] at s
  rw [LinearMap.comp_apply,← ee,← ee,s,map_zero,LinearMap.zero_apply]

theorem endpoint_value (e : LogWitness P j M f X) (gu : ArrayGraded (wt j.parity P.g) 1 U)
    (hu : U [] = 0) (hv : V [] = 0) (h : Compares P j f U V)
    (ht : Reaches P j M 1 (Gauge.correction (raw P j) X U) t) :
    t = V - (raw P j).m := by
  let A := Gauge.F (wt j.parity P.g) X U
  let π : W P →ₗ[k] Letters k (E P) := corestrict
  let Z := π.comp (pack (wt j.parity P.g) 1 ((raw P j).m+t))
  have en : 1+deviation f = expand f := by unfold deviation;abel
  have E : (expand f).comp (A 0) = (insertionBar (wt j.parity P.g) V).comp (expand f) := by
    unfold A
    rw [Gauge.F_initial hu]
    exact h
  have step (n : ℕ) :
      Series.slope k A n =
        logarithm (deviation f) e.nil * A n -
          A n * logarithm (deviation f) e.nil := by
    rw [← e.pack_eq]
    exact Gauge.F_step (tail_grade P e.pos) gu n
  have val : Z = π.comp (insertionBar (wt j.parity P.g) V) :=
    Series.final_value _ _ _ e.nil en A π Z step (core_limit P ht) E
  have U₁ : (raw P j).m+t = V := by
    funext w
    rw [← pack_uncurved (wt j.parity P.g) hv] at val
    exact (congrFun (pack_read (wt j.parity P.g) 1 ((raw P j).m+t)) w).symm.trans
      ((LinearMap.congr_fun val (word w)).trans (congrFun (pack_read (wt j.parity P.g) 1 V) w))
  rw [← U₁,add_sub_cancel_left]

theorem target_grade (h : V - (raw P j).m ∈ Pos P j M 1) :
    ArrayGraded (wt j.parity P.g) 1 V := by
  classical
  have a := tail_grade P h
  have e : ArrayGraded (wt j.parity P.g) 1 (V-(raw P j).m+(raw P j).m) := by
    intro w z hz
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with hz|hz
    · exact a w z hz
    · exact (raw P j).grade w z hz
  rwa [sub_add_cancel] at e


theorem gauge_edge (e : LogWitness P j M f X) (hu : U [] = 0) (hv : V [] = 0)
    (h : Compares P j f U V) (m : MC P j M (U-(raw P j).m)) :
    MC P j M (V-(raw P j).m) ∧
    MCInterval P j M (U-(raw P j).m) (V-(raw P j).m)
      (Gauge.correction (raw P j) X U) (Gauge.dt X) := by
  have gu := target_grade P m.1
  have sq := (corrected_square (raw P j) hu gu).mp m.2
  obtain ⟨t,t₁,t₂⟩ := reaches_exists P (alpha_adic P e.pos m.1)
  have ep := endpoint_value P e gu hu hv h t₂
  rw [ep] at t₁ t₂
  exact ⟨⟨t₁,(corrected_square (raw P j) hv (target_grade P t₁)).mpr (target_square P e h sq)⟩,
    interval_of_value P e.pos m.1 gu hu sq t₂⟩

theorem gauge_component (e : LogWitness P j M f X) (hu : U [] = 0) (hv : V [] = 0)
    (h : Compares P j f U V) (m : MC P j M (U-(raw P j).m)) :
    Joined P j M (U-(raw P j).m) (V-(raw P j).m) := by
  obtain ⟨t,edge⟩ := gauge_edge P e hu hv h m
  exact ⟨m,t,.rel _ _ ⟨m,t,_,_,edge⟩⟩

#print axioms endpoint_value
#print axioms target_square
#print axioms gauge_edge
#print axioms gauge_component
end AnyOrbit
end Prism
end Taylor
end HigherReconstruction.OddRoof
