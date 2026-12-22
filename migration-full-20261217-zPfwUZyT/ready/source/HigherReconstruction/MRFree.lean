import HigherReconstruction.MQFinite
import HigherReconstruction.D5GeoSuperCoh
import HigherReconstruction.KIBRTV

/-!
# The free summand really dies in the chosen dg model

The contractible factorization is (d₀,d₁)=(1,w) on S¹. In even
degree a closed endomorphism has equal diagonal components. The odd
pair (0,a) bounds (a,a). The component at the free module uses the
existing comparison via the actual odd-to-even cokernel; no additional
equivalence or hypothesis that Γ(R) is zero is made.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF
open FiniteQuotient FiniteQuotient.Recognition.Periodic HHPrimitive
open HigherReconstruction.Periodic
universe u
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 160000
variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
  (h : Hyp S R)

def line : MF S h.w 1 1 where
  d₀ := LinearMap.id
  d₁ := LinearMap.lsmul S _ h.w
  d₀₁ _ := rfl
  d₁₀ _ := rfl

def lineFrame : Frame (h:=h) (line h) R where
  e := {
    i := (h.pow 1).i
    p := h.scalar.p.comp (LinearMap.proj 0)
    inj := h.cancel 1
    onto := by
      intro y
      obtain ⟨x,e⟩ := h.onto y
      exact ⟨fun _ => x,e⟩
    exactness := by
      intro x
      change algebraMap S R (x 0) = 0 ↔ ∃ y, h.w • y = x
      rw [← h.kernel]
      constructor
      · intro e
        funext j
        rw [Subsingleton.elim j 0]
        exact e
      · intro e
        exact congrFun e 0 }
  first := rfl

variable (k : Type u) [Field k] [Algebra k S]

theorem even_line (x : (line h).ZE k) :
    (line h).d (0,x.val.1) = x.val := by
  have same (v : Fin 1 → S) : x.val.1 v = x.val.2 v := by
    have a := LinearMap.congr_fun (congrArg Prod.fst ((line h).e_z x)) v
    exact sub_eq_zero.mp (show x.val.1 v - x.val.2 v = 0 from a)
  apply Prod.ext
  · apply LinearMap.ext
    intro v
    change (line h).d₁ 0 + x.val.1 v = x.val.1 v
    rw [map_zero,zero_add]
  · apply LinearMap.ext
    intro v
    change x.val.1 v + 0 = x.val.2 v
    rw [add_zero,same]

theorem null_line (z : COS.H (Roll.L k (line h)) 0) : z = 0 := by
  obtain ⟨x,rfl⟩ := (Roll.classesE k (line h) (i:=0) rfl).onto z
  exact (Roll.cycleE_zero k (line h) (i:=0) rfl x).mpr ⟨_,even_line h k x⟩

namespace ProbeModel.Orlov
variable {h k} {Y : Cat.World.{u,u+1} k}
  {Γ : ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (o : Orlov h Y Γ) (image : ExactImage R Y.G Γ)

include o image in
theorem free_zero : Y.G.IsZero (Γ R) := by
  let p := o.atModule (lineFrame h) image
  let a := (p.equiv 0).trans (Y.B.cohom (Γ R) (Γ R) 0)
  obtain ⟨z,e⟩ := a.surjective ⟨Y.G.one (Γ R),Y.G.one_mem _⟩
  rw [null_line h k z,map_zero] at e
  exact congrArg Subtype.val e.symm

end ProbeModel.Orlov
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open D5Contact.Formal.Geometry ResidueDual.Node.Chart PointRecovery.Morita
open Periodic FiniteQuotient
set_option maxRecDepth 12500
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 190000
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [DecidableEq I] [Fintype I] {E : Equation k I R}
  {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
  (p : Models E Y Γ) (image : ExactImage R Y.G Γ)

include p image in
theorem free : Y.G.IsZero (Γ R) := by
  letI := ambientAlgebra E
  exact p.source.free_zero image

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.line
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.lineFrame
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.even_line
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.null_line
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.Orlov.free_zero
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.free
