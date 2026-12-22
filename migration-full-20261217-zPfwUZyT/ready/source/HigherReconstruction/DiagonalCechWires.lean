import HigherReconstruction.DiagonalDualCocone
import HigherReconstruction.DiagonalDualWire

/-!
# Reindex the Čech telescope by genuine probes

The same degree renumbering is applied to the source and target of the
augmented diagram. Neither the deformation parameter s nor the periodic
unit is a coordinate in the intended application.
-/

namespace HigherReconstruction.DiagonalDualProbe
noncomputable section
open FormalDiagonalHessian DiagonalDual DiagonalRight DiagonalCurved DiagonalRect DiagonalWeights
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
    {M : Type u} [AddCommGroup M] [Module (Periodic A) M] [Module A M]
    [IsScalarTower A (Periodic A) M]
open DiagonalTower DiagonalCech DiagonalEnriched
variable {J : Type v} (Y U : Probe A p) (x : J → A)

def bias : List J → ℤ
  | [] => 0
  | _::s => bias s + 1

theorem bias_length (s : List J) : bias s = s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [bias,ih,List.length_cons,Nat.cast_add,Nat.cast_one]

def baseWire : (s : List J) →
    Wire (hom Y.obj U.obj) (renumber (hom Y.obj U.obj) s) (bias s)
  | [] => Wire.id _
  | _::s => (baseWire s).later

def stageWire (i : ℕ) : (s : List J) →
    Wire (hom Y.obj (raised U x s i).obj) ((dualSystem (hom Y.obj U.obj) x s).stage i) (bias s)
  | [] => Wire.id _
  | j::s => addWire (raised U x s i).obj (x j ^ (i+1)) Y (stageWire i s)

theorem wire_leg (i : ℕ) (s : List J) (X : (alg Y).Obj)
    (n t : ℤ) (e : n+bias s = t) (z : (hom Y.obj (raised U x s i).obj).X t) :
    ((augment (hom Y.obj U.obj) x s).leg i).app n ((stageWire Y U x i s).app n t e z) =
      (baseWire Y U s).app n t e ((((diagram Y U x s).leg i).atObj X).app t z) := by
  induction s generalizing n with
  | nil =>
    obtain ⟨rfl⟩ : n=t := by rw [bias] at e; omega
    rfl
  | cons j s ih =>
    rw [bias] at e
    exact ih (n+1) (by omega) (upper (raised U x s i).obj (x j ^ (i+1)) Y t z)

theorem row_transition (i : ℕ) (s : List J) (j : J) (X : (alg Y).Obj)
    (t m : ℤ) (e : m+1=t)
    (z : (hom Y.obj (raised U x (j::s) i).obj).X t) :
    lower (raised U x s (i+1)).obj (x j ^ (i+1+1)) Y t m e
        ((((diagram Y U x (j::s)).up i).atObj X).app t z) =
      x j • (((diagram Y U x s).up i).atObj X).app m
        (lower (raised U x s i).obj (x j ^ (i+1)) Y t m e z) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  have h (w : (raised U x s (i+1)).space) :
      algebraMap A (Periodic A) (x j) • w = x j • w := IsScalarTower.algebraMap_smul _ _ _
  exact h _

#print axioms stageWire
#print axioms wire_leg
#print axioms row_transition
end
end HigherReconstruction.DiagonalDualProbe
