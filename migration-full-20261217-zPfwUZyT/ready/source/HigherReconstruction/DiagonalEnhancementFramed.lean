import HigherReconstruction.DiagonalEnhancementRestrict
import HigherReconstruction.DiagonalMoritaModel
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


variable {A A' : Type v} [CommRing A] [CommRing A'] {p : Periodic A} {p' : Periodic A'}
    (φ : k →+* A) (ψ : k →+* A') (P : Probe A p → Prop) (Q : Probe A' p' → Prop)

def framed : Category.{u,v,v+1} k where
  Obj := Subtype P
  dg := model φ Subtype.val

theorem framed_pair (x₀ x₁ : Subtype P) :
    (framed φ P).dg.full (fun i : Bool => if i then x₁ else x₀) =
      pair φ x₀.val x₁.val := by
  have e : (fun i : Bool => (if i then x₁ else x₀).val) =
      fun i : Bool => if i then x₁.val else x₀.val := by
    funext i
    cases i <;> rfl
  exact congrArg (model φ) e

theorem framed_restrict (r : Route (framed φ P) (framed ψ Q))
    {x₁ : Subtype P} {y₁ : Subtype Q} (h : r.carries x₁ y₁) (x₀ : Subtype P) :
    ∃ y₀ : Subtype Q, Table.Path (pair φ x₀.val x₁.val) (pair ψ y₀.val y₁.val) := by
  obtain ⟨y₀,e⟩ := r.named h x₀
  refine ⟨y₀,?_⟩
  rw [framed_pair,framed_pair] at e
  exact e

#print axioms framed_pair
#print axioms framed_restrict
end HigherReconstruction.PointRecovery.Morita
end
