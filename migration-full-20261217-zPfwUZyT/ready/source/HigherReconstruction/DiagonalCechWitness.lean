import HigherReconstruction.DiagonalCechWires

/-!
# The true ΦΔᵣ augmented diagram has a Čech telescope witness

The transition scales the dual-generator components by their coordinate,
including the second row at every nesting level. This is checked in
addition to the objectwise identifications; no limit equivalence is an
input here.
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

theorem wire_move (i : ℕ) (s : List J) (X : (alg Y).Obj)
    (n t : ℤ) (e : n+bias s = t) (z : (hom Y.obj (raised U x s i).obj).X t) :
    ((dualSystem (hom Y.obj U.obj) x s).move i (i+1) (Nat.le_succ _)).app n
      ((stageWire Y U x i s).app n t e z) =
    (stageWire Y U x (i+1) s).app n t e ((((diagram Y U x s).up i).atObj X).app t z) := by
  induction s generalizing n t with
  | nil =>
    obtain ⟨rfl⟩ : n=t := by rw [bias] at e; omega
    rfl
  | cons j s ih =>
    rw [bias] at e
    apply Prod.ext
    · exact ih (n+1) t (by omega) (upper (raised U x s i).obj (x j ^ (i+1)) Y t z)
    · let m := n+bias s
      have he : m+1=t := by unfold m; omega
      let w := lower (raised U x s i).obj (x j ^ (i+1)) Y t m he z
      change (x j)^((i+1)-i) •
          ((dualSystem (hom Y.obj U.obj) x s).move i (i+1) (Nat.le_succ _)).app n
            ((stageWire Y U x i s).app n m rfl w) =
        (stageWire Y U x (i+1) s).app n m rfl
          (lower (raised U x s (i+1)).obj (x j ^ (i+1+1)) Y t m he
            ((((diagram Y U x (j::s)).up i).atObj X).app t z))
      rw [show i+1-i=1 by omega,pow_one,ih n m rfl w,row_transition,map_smul]

def witness (s : List J) (X : (alg Y).Obj)
    (h : Quasi (augment (hom Y.obj U.obj) x s).fromHocolim) :
    Witness (diagram Y U x s) X where
  b := bias s
  T := dualSystem (hom Y.obj U.obj) x s
  E := renumber (hom Y.obj U.obj) s
  proj := augment (hom Y.obj U.obj) x s
  base := baseWire Y U s
  term i := stageWire Y U x i s
  move i := wire_move Y U x i s X
  leg i := wire_leg Y U x i s X
  telescope := h

#print axioms wire_move
#print axioms witness
end
end HigherReconstruction.DiagonalDualProbe
