import HigherReconstruction.DiagonalSupportThick
import HigherReconstruction.DiagonalBRTVHull
import HigherReconstruction.DiagonalWalkTheory
import HigherReconstruction.DiagonalEnhancementFramed

/-! The split-generator used for Keller is precisely the marked
object of the original framed category, including H⁰ retracts. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
universe u v
variable {k : Type u} [Field k] {A : Type (max u v)} [CommRing A]
variable {p : Periodic A} (φ : k →+* A)
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 135000

structure ActualFramedClosure31 (P : Probe A p → Prop) : Prop where
  shift : ∀ {X} (n : ℤ), P X → P (X.shift n)
  extension : ∀ {X Y} (e : Cones.Extension X Y), P X → P Y → P e.join
  summand : ∀ {X Y} (_e : (Morita.pair φ Y X).Split false true), P X → P Y

theorem actualFramedClosure_onThick31 {P : Probe A p → Prop} (E : ActualFramedClosure31 φ P)
    {K X : Probe A p} (hK : P K) (hX : Cones.Thick φ K X) : P X := by
  induction hX with
  | start => exact hK
  | shift n h ih => exact E.shift n ih
  | extension e h₁ h₂ ih₁ ih₂ => exact E.extension e ih₁ ih₂
  | summand e h ih => exact E.summand e ih

theorem actualFramedClosure_marked31 {P : Probe A p → Prop} (E : ActualFramedClosure31 φ P)
    (K : Probe A p) {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single U).Embedding (framed φ (Cones.Thick φ K)).dg)
    (h : (F.obj ()).val=K) (h₀ : P (F.obj ()).val)
    (X : (framed φ (Cones.Thick φ K)).Obj) :
    P X.val := actualFramedClosure_onThick31 φ E (h ▸ h₀) X.property

#print axioms actualFramedClosure_onThick31
#print axioms actualFramedClosure_marked31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
