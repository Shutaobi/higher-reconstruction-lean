import HigherReconstruction.DiagonalGraphTable
import HigherReconstruction.DiagonalWalkNativeHochTupleLinear31

/-! A forbidden left-to-right arrow in the original triangular dg
graph is the actual zero homogeneous input, and hence annihilates any
literal multilinear Walk coefficient in every prefix. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open Table.Graph
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable (F : L.Embedding M)
variable {x y z : S ⊕ T} {a : S} {b : T} {p r n : ℤ}
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 145000
local notation "B" => (Table.Graph.glue F)

theorem nativeGraphForbiddenSlotZero31 {f : TermsAt B r} (hf : Multilinear f)
    (v : Walk B (.inr b) z) (u : Walk B x (.inl a))
    (c : (B.hom (.inl a) (.inr b)).X p) (h : v.deg+(p-1+u.deg)+r=n) :
    Slot f v u h c=0 := by
  obtain ⟨H,hH⟩ := hf (p:=p) (n:=n) v u h
  have h₀ : c=0 := by
    change PUnit at c
    cases c
    rfl
  exact (hH c).trans ((congrArg H h₀).trans (map_zero H))

def NativeGraphBadWord31 (w : Walk B x y) : Prop :=
  ∀ (r n : ℤ) (f : TermsAt B r), Multilinear f →
    ∀ {z : S ⊕ T} (v : Walk B y z) (h : (v.append w).deg+r=n),
      f (v.append w) h=0

theorem nativeGraphBad_cons31 {w : Walk B x y} (h : NativeGraphBadWord31 F w)
    (c : (B.hom y z).X p) : NativeGraphBadWord31 F (.cons c w) := by
  intro r n f hf t v he
  let v' := v.append (.cons c (.nil y))
  have hw : v.append (.cons c w)=v'.append w := nativeHochAppendOnePrefix31 v c w
  have h' : (v'.append w).deg+r=n := (congrArg (fun w : Walk B x t => w.deg+r) hw).symm.trans he
  exact (term_congr f hw).trans (h r n f hf v' h')

theorem nativeGraphBad_forbidden31 (c : (B.hom (.inl a) (.inr b)).X p) (w : Walk B x (.inl a)) :
    NativeGraphBadWord31 F (.cons c w) := by
  intro r n f hf z v h
  have he : v.deg+(p-1+w.deg)+r=n := by rw [deg_append,deg_cons] at h;exact h
  exact nativeGraphForbiddenSlotZero31 F hf v w c he

theorem nativeGraphLeftToRight_bad31 (w : Walk B (.inl a) y) :
    (∃ b : T, y=.inr b) → NativeGraphBadWord31 F w := by
  induction w with
  | nil =>
      rintro ⟨b,hb⟩
      cases hb
  | @cons y z p c w ih =>
      rintro ⟨b,rfl⟩
      cases y with
      | inl a' => exact nativeGraphBad_forbidden31 F c w
      | inr b' => exact nativeGraphBad_cons31 F (ih ⟨b',rfl⟩) c

#print axioms nativeGraphForbiddenSlotZero31
#print axioms nativeGraphBad_cons31
#print axioms nativeGraphBad_forbidden31
#print axioms nativeGraphLeftToRight_bad31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
