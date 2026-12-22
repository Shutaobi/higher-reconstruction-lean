import HigherReconstruction.NRVerdier
import HigherReconstruction.PeifferPerfectPath

/-!
# Pointwise Drinfeld up to isomorphism along the replacement legs

For each oriented edge repleteness is needed on the actual *target*
of its quotient comparison, not indiscriminately on all middle vertices.
The very same perfect presentation is retained.
-/
noncomputable section
namespace HigherReconstruction.Periodic.Cat
open HHPrimitive.COS
universe u v
variable {k : Type u} [Field k] {X Y : World.{u,v} k}
  {a : DG.Model X.B} {b : DG.Model Y.B}

namespace DG.Model
variable {O U : Type v} {C : Cat.{u} O} {D : Cat.{u} U}
  [Enriched k C] [Enriched k D] {A : DG k C} {B : DG k D}

structure UpToTarget (a : DG.Model A) (b : DG.Model B) : Prop where
  replete : b.V.IsoTriangles
  down : Drinfeld A a.W a.q C.Intrinsic b.W
  extend : ExtendsTo a.W a.Z.B a.ι b.Z.B

theorem UpToTarget.universal {a : DG.Model A} {b : DG.Model B} (h : a.UpToTarget b) :
    a.Universal b :=
  ⟨UpTo.exact h.replete (Drinfeld.up h.down),h.extend⟩
end DG.Model

namespace Path
def ByIsomorphism : ∀ {X Y : World.{u,v} k}, Path X Y → DG.Model X.B → DG.Model Y.B → Prop
  | _, _, .forward _ _, a, b => a.UpToTarget b
  | _, _, .symm p, a, b => ByIsomorphism p b a
  | _, _, .comp p q, a, b => ∃ c, ByIsomorphism p a c ∧ ByIsomorphism q c b

theorem actual (p : Path X Y) :
    ∀ a b, p.ByIsomorphism a b → p.Models a b := by
  induction p with
  | forward t e => exact fun _ _ h => DG.Model.UpToTarget.universal h
  | symm q ih => exact fun _ _ h => ih _ _ h
  | comp p q ih jh =>
    rintro a b ⟨c,h,s⟩
    exact ⟨c,ih _ _ h,jh _ _ s⟩
end Path

namespace Perfect
def withIsomorphism (P : AlgebraDG k → World.{u,v} k)
    (M : ∀ A, DG.Model (P A).B)
    (lift : ∀ {A B}, Edge A B → ∃ (f : (P A).O → (P B).O)
      (F : Functor (P A).G (P B).G f) (s : DG.Strict (P A).B (P B).B F), s.Quasi)
    (d : ∀ A B, (M A).UpToTarget (M B)) : Perfect.{u,v} k where
  perf := P
  model := M
  extension := lift
  universal A B := (d A B).universal

theorem keller_of_iso (K : Perfect.{u,v} k) (a : DG.Model X.B) (T : X.O)
    (e : X.G.Generator T → ∃ p : Path X (K.perf (X.B.endDG T)),
      p.ByIsomorphism a (K.model (X.B.endDG T))) : K.Keller a T := by
  intro gen
  obtain ⟨p,h⟩ := e gen
  exact ⟨p,p.actual _ _ h⟩
end Perfect
end HigherReconstruction.Periodic.Cat
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.Periodic.Cat.DG.Model.UpToTarget
#print axioms HigherReconstruction.Periodic.Cat.DG.Model.UpToTarget.universal
#print axioms HigherReconstruction.Periodic.Cat.Path.ByIsomorphism
#print axioms HigherReconstruction.Periodic.Cat.Path.actual
#print axioms HigherReconstruction.Periodic.Cat.Perfect.withIsomorphism
#print axioms HigherReconstruction.Periodic.Cat.Perfect.keller_of_iso
