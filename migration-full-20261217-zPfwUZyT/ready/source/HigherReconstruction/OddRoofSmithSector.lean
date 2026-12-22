import HigherReconstruction.OddRoofDiscPotential
/-! The logarithm of an actual parity-unfolded arrow is itself fixed.
This is special to such an arrow; it is false for an arbitrary unmarked
strict comparison. The proof works on each period-parity summand before
passing to Taylor coefficients. -/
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
namespace LaurentRoof
namespace SmithMark
variable [CharZero k]
variable (P : Palette k I) {m n : Co k P.S}

open HigherReconstruction.ContactFormal.BarLog
open Gauge
section Sectors
omit [CharZero k]
variable {A : Type*} {g : A → ℤ} {f : Co k A}

abbrev sector (k A : Type*) [Field k] (p : ℤ) : Submodule k (Words k (A × ℤ)) :=
  Supported k (fun v => charge true v ≡ p [ZMOD 2])

theorem sector_word (w : List (A × ℤ)) : word (k:=k) w ∈ sector k A (charge true w) :=
  supported_word rfl

theorem sector_expand (hf : Parity g g 0 f) {p : ℤ} {x : Words k (A × ℤ)}
    (hx : x ∈ sector k A p) :
    expand (lift true g g 0 f) x ∈ sector k A p := by
  apply map_mem_of_single
  intro w hw
  let v := FreeMonoid.toList w
  have e : charge true v ≡ p [ZMOD 2] := (Finsupp.mem_supported k x).mp hx hw
  change expand (lift true g g 0 f) (word v) ∈ _
  rw [expand_word]
  have hh : ∀ r ∈ cuts v, (r.map (letter ∘ lift true g g 0 f)).prod ∈ sector k A p := by
    intro r hr
    have t := hf.blocks true r
    rw [(cut_blocks hr).1] at t
    exact supported_imp t (fun _ h => h.2.trans e)
  generalize cuts v = l at hh ⊢
  induction l with
  | nil => exact (sector k A p).zero_mem
  | cons r rs ih =>
    exact (sector k A p).add_mem (hh _ List.mem_cons_self)
      (ih fun q hq => hh _ (List.mem_cons_of_mem _ hq))

theorem sector_step (hf : Parity g g 0 f) {p : ℤ} {x : Words k (A × ℤ)}
    (hx : x ∈ sector k A p) :
    deviation (lift true g g 0 f) x ∈ sector k A p :=
  (sector k A p).sub_mem (sector_expand hf hx) hx

theorem sector_out {p : ℤ} {x : Words k (A × ℤ)} (hx : x ∈ sector k A p)
    (a : A × ℤ) (ha : a ∈ (corestrict x).support) : a.2 ≡ p [ZMOD 2] := by
  by_contra ne
  apply Finsupp.mem_support_iff.mp ha
  refine linear_kill ((Finsupp.lapply a).comp corestrict) ?_ hx
  intro v hv
  rw [LinearMap.comp_apply,Finsupp.lapply_apply,corestrict_word]
  match v with
  | [] | _::_::_ => rfl
  | [b] =>
    refine Finsupp.single_eq_of_ne ?_
    intro e
    subst b
    apply ne
    simpa only [Unfold.charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,step,
      one_mul,add_zero] using hv

end Sectors

theorem log_fixed {A : Type*} {g : A → ℤ} {f : Co k A} (hf : Parity g g 0 f)
    (nil : LocallyNilpotent (deviation (lift true g g 0 f))) :
    Fixed (Characteristic.read (logarithm (deviation (lift true g g 0 f)) nil)) := by
  apply fixed_of_parity
  intro w a ha
  have hx := log_stable nil (sector_step hf) (sector_step hf (sector_word w))
  simpa only [Unfold.charge,step,degree,chargeQ,one_mul] using sector_out hx a ha

theorem boost {f : Co k P.S} (hf : Parity P.g P.g 0 f) {M : ℤ} {X : Arrays P}
    (h : AnyOrbit.LogWitness P .odd M (lift true P.g P.g 0 f) X) :
    AnyOrbit.LogWitness P .fixed M (lift true P.g P.g 0 f) X := by
  have eq : X = Characteristic.read (logarithm (deviation (lift true P.g P.g 0 f)) h.nil) := by
    rw [← h.pack_eq,pack_read]
  have t : Fixed X := eq.symm ▸ log_fixed hf h.nil
  exact ⟨h.nil,h.pack_eq,⟨⟨h.pos.1,mem_fixed.mpr t⟩,h.pos.2⟩⟩

#print axioms sector_expand
#print axioms sector_step
#print axioms sector_out
#print axioms log_fixed
#print axioms boost
end SmithMark
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
