import HigherReconstruction.XZBarExact
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The actual normalized bar quotient in degree zero

The equivalence is induced by restriction, via the first isomorphism
theorem on the kernel of the outgoing differential. Its source is not
defined to be the two-coordinate answer.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ PowerSeries
universe u
variable {k : Type u} [Field k]

def norm (k : Type u) [Field k] : Submodule k (Functional k) where
  carrier := {f | Normalized f}
  zero_mem' := by intro w hw; rfl
  add_mem' {f g} hf hg := by
    intro w hw;rw [LinearMap.add_apply,hf _ hw,hg _ hw,add_zero]
  smul_mem' a f hf := by
    intro w hw; rw [LinearMap.smul_apply,hf _ hw,smul_zero]

def normD (t : ℤ) : norm k →ₗ[k] norm k :=
  ((delta t).comp (norm k).subtype).codRestrict (norm k)
    (fun f => normalized_barD t f.property)

theorem normD_val (t : ℤ) (f : norm k) : (normD t f).val = barD t f.val := rfl
theorem normD_sq (t : ℤ) (f : norm k) : normD (t+1) (normD t f) = 0 := by
  apply Subtype.ext;exact delta_square t f.property

abbrev Cycles (k : Type u) [Field k] : Submodule k (Functional k) :=
  norm k ⊓ LinearMap.ker (delta 0)
def boundaries : norm k →ₗ[k] Cycles k :=
  ((delta (-1)).comp (norm k).subtype).codRestrict (Cycles k) (fun f => by
    have h := delta_square (-1) (f := f.val) f.property
    rw [neg_add_cancel] at h
    exact ⟨normalized_barD (-1) f.property,LinearMap.mem_ker.mpr h⟩)

def represent (f : Functional k) (hn : Normalized f) (hc : barD 0 f = 0) : Cycles k :=
  ⟨f,hn,LinearMap.mem_ker.mpr hc⟩

theorem cycles_closed (f : Cycles k) : barD 0 f.val = 0 :=
  LinearMap.mem_ker.mp f.property.2

def coord : Cycles k →ₗ[k] PowerSeries k × PowerSeries k where
  toFun f := readBar f.val
  map_add' f g := read_sum f.val g.val
  map_smul' a f := by
    change readBar (a • f.val) = a • readBar f.val
    apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;> simp [readBar]

theorem coord_ker : LinearMap.range (boundaries (k := k)) = LinearMap.ker coord := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    exact LinearMap.mem_ker.mpr (read_delta (-1) g.val)
  · intro f hf
    have he : readBar f.val = 0 := LinearMap.mem_ker.mp hf
    obtain ⟨g,hn,hg⟩ := (kernel_exact f.property.1 (cycles_closed f)).mp he
    exact ⟨⟨g,hn⟩,Subtype.ext hg.symm⟩

theorem coord_surj : Function.Surjective (coord (k := k)) := by
  rintro ⟨a,b⟩
  obtain ⟨hn,_,hc⟩ := seriesBar_cycle a b
  exact ⟨represent _ hn hc,read_seriesBar _ _⟩

section GeneralQuotient
variable {U : Type u} [AddCommGroup U] [Module k U] {X Y : Submodule k U}

abbrev ModRange (b : X →ₗ[k] Y) := Y ⧸ LinearMap.range b
def rangeMap (b : X →ₗ[k] Y) (r : Y →ₗ[k] PowerSeries k × PowerSeries k) (h : LinearMap.range b = LinearMap.ker r)
    (hs : Function.Surjective r) : ModRange b ≃ₗ[k] PowerSeries k × PowerSeries k :=
  (Submodule.quotEquivOfEq _ _ h).trans (r.quotKerEquivOfSurjective hs)
def rangeClass (b : X →ₗ[k] Y) (y : Y) : ModRange b := Submodule.Quotient.mk y
end GeneralQuotient

set_option maxHeartbeats 300000
abbrev BarH0 (k : Type u) [Field k] := ModRange (k := k) (U := Functional k) (X := norm k) (Y := Cycles k) (boundaries (k := k))
def barEquiv (k : Type u) [Field k] : BarH0 k ≃ₗ[k] PowerSeries k × PowerSeries k :=
  rangeMap (k := k) (U := Functional k) (X := norm k) (Y := Cycles k) (boundaries (k := k)) (coord (k := k)) (coord_ker (k := k)) (coord_surj (k := k))

def barClass (f : Cycles k) : BarH0 k := rangeClass (k := k) (U := Functional k) (X := norm k) (Y := Cycles k) (boundaries (k := k)) f
theorem barEquiv_mk (f : Cycles k) : barEquiv k (barClass f) = readBar f.val := rfl

def barToAbsolute (k : Type u) [Field k] : BarH0 k ≃ₗ[k] AbsoluteH0 k :=
  (barEquiv k).trans (absoluteH0Equiv k).symm

theorem comparison_on_representatives (f : Cycles k) :
    absRepresentatives k (barToAbsolute k (barClass f)) = restrict f.val := by
  apply (absoluteCochainsEquiv k).injective
  change absoluteH0Equiv k (barToAbsolute k (barClass f)) = readPS (restrict f.val)
  exact ((absoluteH0Equiv k).apply_symm_apply (readBar f.val)).trans
    (read_write (readBar f.val).1 (readBar f.val).2).symm

#print axioms coord_ker
#print axioms barEquiv
#print axioms comparison_on_representatives
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
