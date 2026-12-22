import HigherReconstruction.OddRoofDRLiteralTaylorFirst

/-! The singleton diagonal of the actual canonical Taylor map is injective.
The proof uses the quasi-isomorphism on the same window through its exact
coefficient identity, not an abstract identification of cohomology. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorFirstRead
open TargetAction DiscChart
open HigherReconstruction.DiagonalTower (Chain Quasi)
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 135000

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W)
  (f : Chain (source k I W 1) (target P .even (W:ℤ) 1))
local notation "A" => Mixed.Grade k I W 1
local notation "J" => SourcePair.SourceFixed k I W
local notation "D" => TargetAction.Degree P W
local notation "F₁" => TaylorCanonicalCut.F T 1 1
local notation "u₁" => sourceSingle (k:=k) (I:=I) (W:=W)

def singletonArray : J 1 →ₗ[k] Arrays P :=
  (core (P:=P) (W:=W)).comp ((InvariantCut.fixed (k:=k) D 1).subtype.comp F₁)

theorem singleton_sum
    (e : ∀ p (x : A p), (f.app p x).val = core (F₁ (input p x)).val) :
    (singletonArray T).comp u₁ =
      (strip (P:=P) (W:=W)).comp (DirectSum.lmap f.app) := by
  apply DirectSum.linearMap_ext
  intro p
  apply LinearMap.ext
  intro x
  change singletonArray T (u₁ (DirectSum.lof k ℤ A p x)) =
    strip (P:=P) (W:=W) (DirectSum.lmap f.app (DirectSum.lof k ℤ (source k I W 1).X p x))
  rw [sourceSingle_input,DirectSum.lmap_lof]
  exact (e p x).symm.trans (DirectSum.toModule_lof
    (φ:=fun q : ℤ => (tail P .even (W:ℤ) 1 (q+1)).subtype) k p (f.app p x)).symm

theorem singleton_injective (hf : Quasi f)
    (e : ∀ p (x : A p), (f.app p x).val = core (F₁ (input p x)).val) :
    Function.Injective F₁ := by
  intro x y h
  obtain ⟨a,rfl⟩ := sourceSingle_surjective x
  obtain ⟨b,rfl⟩ := sourceSingle_surjective y
  have u : ((singletonArray T).comp u₁) a = ((singletonArray T).comp u₁) b :=
    congrArg (fun z : InvariantCut.fixed (k:=k) D 1 => core (P:=P) (W:=W) z.val) h
  rw [singleton_sum T f e] at u
  exact congrArg u₁ ((DirectSum.lmap_injective f.app).mpr
    (quasi_first_injective f hf) (strip_injective P W u))

#print axioms singleton_sum
#print axioms singleton_injective
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TaylorFirstRead
