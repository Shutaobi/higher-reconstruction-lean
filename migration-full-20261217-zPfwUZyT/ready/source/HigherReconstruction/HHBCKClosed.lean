import HigherReconstruction.HHBarKResolution
import Mathlib.CategoryTheory.Category.Basic

/-! Actual homogeneous closed maps between dg right-Q modules and
their null-homotopies. This is before applying Keller's localization. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open BarCoderivation
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] {M : Model k A R} (P : DGSide M Q)

structure Obj where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module k V]
  dg : Target P V
  spans : (⨆ i, dg.weight i) = ⊤
  independent : iSupIndep dg.weight

attribute [instance] Obj.add Obj.mod

variable {P}
structure Closed (X Y : Obj P) where
  f : X.V →ₗ[k] Y.V
  graded : X.dg.GrMap Y.dg 0 f
  chain : ∀ x, Y.dg.δ (f x) = f (X.dg.δ x)

namespace Closed
variable {V W X Y : Obj P}

@[ext] theorem ext {f g : Closed X Y} (e : f.f = g.f) : f = g := by
  cases f
  cases g
  cases e
  rfl

def ident (X : Obj P) : Closed X X :=
  ⟨LinearMap.id, ⟨fun _ _ => rfl, fun i z hz => by simpa using hz⟩, fun _ => rfl⟩

def comp (f : Closed X Y) (g : Closed Y W) : Closed X W where
  f := g.f.comp f.f
  graded := ⟨fun z q => by simp only [LinearMap.comp_apply,f.graded.1,g.graded.1],
    fun i z hz => by
      have h : f.f z ∈ Y.dg.weight i := by simpa only [add_zero] using f.graded.2 i z hz
      exact g.graded.2 i (f.f z) h⟩
  chain z := by simp only [LinearMap.comp_apply,g.chain,f.chain]

/-- Homotopy of closed degree-zero maps in the original right-module
convention. The maps themselves are not sent through an alternative model. -/
def Homotopic (f g : Closed X Y) : Prop :=
  ∃ h : X.V →ₗ[k] Y.V, X.dg.GrMap Y.dg (-1) h ∧
    ∀ z, f.f z - g.f z = Y.dg.δ (h z) + h (X.dg.δ z)

theorem hom_refl (f : Closed X Y) : Homotopic f f := by
  exact ⟨0,⟨fun _ _ => by simp,fun _ _ _ => by simp⟩,fun _ => by simp⟩

theorem hom_symm {f g : Closed X Y} (h : Homotopic f g) : Homotopic g f := by
  obtain ⟨a,ha,e⟩ := h
  refine ⟨-a,⟨fun z q => by simp [ha.1 z q],fun i z hz => by
    simpa using Submodule.neg_mem _ (ha.2 i z hz)⟩,fun z => ?_⟩
  simp only [LinearMap.neg_apply,map_neg]
  rw [show g.f z - f.f z = -(f.f z - g.f z) by abel,e]
  abel

theorem hom_trans {f g h : Closed X Y} (u : Homotopic f g) (v : Homotopic g h) :
    Homotopic f h := by
  obtain ⟨a,ha,ea⟩ := u
  obtain ⟨b,hb,eb⟩ := v
  refine ⟨a+b,⟨fun z q => by simp [ha.1 z q,hb.1 z q],fun i z hz =>
    Submodule.add_mem _ (ha.2 i z hz) (hb.2 i z hz)⟩,fun z => ?_⟩
  simp only [LinearMap.add_apply,map_add]
  rw [show f.f z - h.f z = (f.f z - g.f z) + (g.f z - h.f z) by abel,ea,eb]
  abel

theorem hom_pre {f g : Closed X Y} (u : Homotopic f g) (p : Closed V X) :
    Homotopic (p.comp f) (p.comp g) := by
  obtain ⟨a,ha,ea⟩ := u
  refine ⟨a.comp p.f,⟨fun z q => by simp only [LinearMap.comp_apply,p.graded.1,ha.1],
    fun i z hz => ha.2 i (p.f z) (by simpa using p.graded.2 i z hz)⟩,fun z => ?_⟩
  simp only [comp,LinearMap.comp_apply,← p.chain]
  exact ea (p.f z)

theorem hom_post {f g : Closed X Y} (u : Homotopic f g) (p : Closed Y W) :
    Homotopic (f.comp p) (g.comp p) := by
  obtain ⟨a,ha,ea⟩ := u
  refine ⟨p.f.comp a,⟨fun z q => by simp only [LinearMap.comp_apply,ha.1,p.graded.1],
    fun i z hz => by simpa only [add_zero] using p.graded.2 (i+(-1)) (a z) (ha.2 i z hz)⟩,
    fun z => ?_⟩
  change p.f (f.f z) - p.f (g.f z) = W.dg.δ (p.f (a z)) + p.f (a (X.dg.δ z))
  rw [p.chain, ← map_sub, ← map_add, ea]

def homotopySetoid (X Y : Obj P) : Setoid (Closed X Y) :=
  ⟨Homotopic,hom_refl,fun h => hom_symm h,fun h i => hom_trans h i⟩

end Closed
end HigherReconstruction.HHBarMap.LiteralK
end
