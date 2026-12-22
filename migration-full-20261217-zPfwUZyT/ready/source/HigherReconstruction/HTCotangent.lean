import HigherReconstruction.HSOpen
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis

/-!
# A cotangent-dimension lower bound for any locally generating tuple
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Height
open IsLocalRing ResidueDual.Node.Sing
open scoped Classical
universe u v w
variable {S : Type u} [CommRing S] {p I : Ideal S} {F : Type v} [Field F] {ι : Type w}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800



structure Cotangent (p : Ideal S) (F : Type v) [Field F] (ι : Type w) where
  π : S →+* F
  fibre : ∀ z, π z = 0 ↔ z ∈ p
  D : S → ι → F
  zero : D 0 = 0
  plus : ∀ a b, D (a+b) = D a + D b
  scale : ∀ a b, b ∈ p → D (a*b) = π a • D b

namespace Cotangent
variable (c : Cotangent p F ι)

def pre (U : Submodule F (ι → F)) : Ideal S where
  carrier := {z | z ∈ p ∧ c.D z ∈ U}
  zero_mem' := ⟨p.zero_mem,by rw [c.zero]; exact U.zero_mem⟩
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,g⟩
    exact ⟨p.add_mem ha hb,by rw [c.plus];exact U.add_mem h g⟩
  smul_mem' := by
    rintro a b ⟨hb,h⟩
    exact ⟨p.mul_mem_left a hb,by rw [smul_eq_mul,c.scale _ _ hb];exact U.smul_mem _ h⟩

theorem local_gen {d : ℕ} {f : S} (hf : f ∈ p) (df : c.D f = 0) (x : Fin d → S)
    (hx : ∀ i, x i ∈ p) (gen : ∀ y ∈ p, At p (Ideal.span {f} ⊔ Ideal.span (Set.range x)) y)
    (b : S) (hb : b ∈ p) :
    c.D b ∈ Submodule.span F (Set.range (c.D ∘ x)) := by
  let U := Submodule.span F (Set.range (c.D ∘ x))
  have le : Ideal.span {f} ⊔ Ideal.span (Set.range x) ≤ c.pre U := by
    rw [sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.span_le]
    refine ⟨⟨hf,by rw [df];exact U.zero_mem⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨hx i,Submodule.subset_span ⟨i,rfl⟩⟩
  obtain ⟨s,hs,h⟩ := gen b hb
  have ne : c.π s ≠ 0 := mt (c.fibre s).mp hs
  have z : c.D (s*b) ∈ U := (le h).2
  rw [c.scale _ _ hb] at z
  have r := U.smul_mem (c.π s)⁻¹ z
  rwa [inv_smul_smul₀ ne] at r

theorem lower [Fintype ι] {d : ℕ} {f : S} (hf : f ∈ p) (df : c.D f = 0)
    (z : ι → S) (hz : ∀ i, z i ∈ p) (dz : ∀ i, c.D (z i) = Pi.basisFun F ι i)
    (x : Fin d → S) (hx : ∀ i, x i ∈ p)
    (gen : ∀ y ∈ p, At p (Ideal.span {f} ⊔ Ideal.span (Set.range x)) y) :
    Fintype.card ι ≤ d := by
  have e : Submodule.span F (Set.range (c.D ∘ x)) = ⊤ := by
    apply top_unique
    rw [←(Pi.basisFun F ι).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [←dz]
    exact c.local_gen hf df x hx gen _ (hz i)
  have h := finrank_range_le_card (R:=F) (c.D ∘ x)
  rw [Set.finrank,e,finrank_top,Module.finrank_pi,Fintype.card_fin] at h
  exact h

#print axioms pre
#print axioms local_gen
#print axioms lower
end Cotangent

end HigherReconstruction.D5Contact.Formal.Geometry.Height

