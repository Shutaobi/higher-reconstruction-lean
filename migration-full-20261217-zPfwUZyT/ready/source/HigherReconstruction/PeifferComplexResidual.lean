import HigherReconstruction.PeifferCountFramesPath
/-! # §3.2: apply a specified complex residual theorem after point recovery -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open Characteristic.K Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open Characteristic.K.HExt.Polar
universe v u w z
variable {K : Type v} [Field K] [CharZero K]
  {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Type w} {B : Type z} [Field A] [Field B]

/-- The literal chart presentation consumes a splitting of the reduced equation,
not an unrelated choice of coefficients; it does not assert contact equivalence. -/
def Presents (A : Type w) [Field A] (f : MvPowerSeries I K)
    (b : I → MvPowerSeries I K) : Prop :=
  ∃ (X : Spec.{v,u,w,0} K I A), X.h = f ∧ X.Square ∧ X.Classify ∧ Nonempty (X.AtKoszul b)

/-- An analytic result is used on the *same* chosen charts and on the actual
unmarked graded all-arity comparison, with no equality of period classes. -/
def Analytic (I J : Type u) (A : Type w) (B : Type z) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Field A] [Field B] : Prop :=
  ∀ (X : Spec.{v,u,w,0} K I A) (Y : Spec.{v,u,z,0} K J B) {e : Bool},
    X.Square → Y.Square → X.Classify → Y.Classify →
    X.Keller Y e → Contact X.h Y.h

theorem finish_analytic {f : MvPowerSeries I K} {g : MvPowerSeries J K}
    {b : I → MvPowerSeries I K} {c : J → MvPowerSeries J K} {e : Bool}
    (x : Presents A f b) (y : Presents B g c)
    (pair : ∀ (X : Spec.{v,u,w,0} K I A) (Y : Spec.{v,u,z,0} K J B),
      X.h = f → Y.h = g → X.Square → Y.Square → X.Classify → Y.Classify →
      X.AtKoszul b → Y.AtKoszul c → Nonempty (X.Keller Y e))
    (cert : Analytic (K:=K) I J A B) : Contact f g := by
  obtain ⟨X,hx,s,a,⟨U⟩⟩ := x
  obtain ⟨Y,hy,t,a',⟨V⟩⟩ := y
  obtain ⟨p⟩ := pair X Y hx hy s t a a' U V
  rw [← hx, ← hy]
  exact cert X Y s t a a' p

#print axioms finish_analytic
end HigherReconstruction.ContactDescent.Small.Bridge

