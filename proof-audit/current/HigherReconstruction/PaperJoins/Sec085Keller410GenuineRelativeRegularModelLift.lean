import Mathlib.CategoryTheory.LiftingProperties.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import HigherReconstruction.PaperJoins.Sec085BoothLowerJointSYMarkedQuotientAndRegularFunctor

/-! Actual chosen right-module source, not an assertion for an arbitrary
`Cat.Perfect`. The model-category part is the lifting axiom in the
Morita model structure (Tabuada / Keller, On dg categories, Thm 4.10).
A distinct, functorial coordinate dictionary reads strict maps between
the two actual models. Its only comparison field, valid for EVERY pair
of composable arrows, concerns composition; it provides no diagonal lift. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive.COS HHBarMap.DGSide Periodic
open CategoryTheory
open PointRecovery.Morita
universe u v w h
set_option autoImplicit false

/-- Definition of idempotent completeness on the actual ordinary category,
unpacked to avoid importing unrelated abelian-category implementations. -/
def GenuineHZeroKaroubian85 (T : Type w) [Category.{h} T] : Prop :=
  ∀ (X : T) (p : X ⟶ X), p ≫ p = p →
    ∃ (A : T) (i : A ⟶ X) (r : X ⟶ A), i ≫ r = 𝟙 A ∧ r ≫ i = p

/-- The standard equivalence between dg functors from a one-object dg
category and a target object with a strict algebra action. -/
structure KellerOneObjectAction85 {k : Type u} [Field k] (D : AlgebraDG k)
    (Y : Periodic.Cat.World.{u,v} k) where
  pt : Y.O
  act : StrictDG D.W D.d (Y.B.endDG pt).W (Y.B.endDG pt).d

structure KellerNativeMap85 {k : Type u} [Field k] (P Y : Periodic.Cat.World.{u,v} k) where
  obj : P.O → Y.O
  graded : Periodic.Cat.Functor P.G Y.G obj
  dg : Periodic.Cat.DG.Strict P.B Y.B graded

def KellerOneObjectAction85.post {k : Type u} [Field k] {D : AlgebraDG k}
    {P Y : Periodic.Cat.World.{u,v} k} (a : KellerOneObjectAction85 D P)
    (g : KellerNativeMap85 P Y) : KellerOneObjectAction85 D Y :=
  ⟨g.obj a.pt, a.act.thenMap (g.dg.endMap a.pt)⟩

/-- Read this frame on genuine small dg categories and their Morita
model category, with * the terminal category. No special facts about
the hypersurface, column, regular module or resulting cohomology maps
occur in the lifting axiom. -/
structure KellerTabuada410ModelFrame85 (V : Type w) [Category.{h} V] where
  t : V
  terminal : Limits.IsTerminal t
  trivialCof : ∀ {A B : V}, (A ⟶ B) → Prop
  MoritaFibrant : V → Prop
  lifting : ∀ {A B : V} (i : A ⟶ B), trivialCof i →
    ∀ (Y : V), MoritaFibrant Y → HasLiftingProperty i (terminal.from Y)

/-- The actual common choice D ↪ per_dg D, functorially available by
factoring D → * as a trivial cofibration followed by a fibration.
`sourcePoint` identifies the inclusion itself with the named regular
q and its exact end dg-algebra edge. An arbitrary `K` does not supply
such a row by itself. -/
structure GenuineKellerRightSource85 {k : Type u} [Field k] {V : Type w} [Category.{h} V]
    (F : KellerTabuada410ModelFrame85 V) (K : Periodic.Cat.Perfect.{u,v} k)
    (D : AlgebraDG k) where
  one : V
  src : V
  incl : one ⟶ src
  acyclicCof : F.trivialCof incl
  fibrantSource : F.MoritaFibrant src
  q : (K.perf D).O
  generator : (K.perf D).G.Generator q
  edge : Edge D ((K.perf D).B.endDG q)
  sourceRead : (one ⟶ src) ≃ KellerOneObjectAction85 D (K.perf D)
  sourcePoint : sourceRead incl = ⟨q,edge.f⟩
  desuspension : ∀ P : (K.perf D).O, ∃ Z, Nonempty ((K.perf D).G.Iso Z P (-1))

/-- In a single target model, `pointRead` is one-object evaluation;
`readMap` is the actual dg functor and its induced exact H* functor.
The last condition is just functoriality of restriction, not existence
of a lift with prescribed restriction. The characterization of Morita
fibrancy reads pretriangulatedness and splitting in the *original H⁰*
of this very Y. -/
structure GenuineKellerRightTarget85 {k : Type u} [Field k] {V : Type w} [Category.{h} V]
    {F : KellerTabuada410ModelFrame85 V} {K : Periodic.Cat.Perfect.{u,v} k} {D : AlgebraDG k}
    (a : GenuineKellerRightSource85 F K D) (Y : Periodic.Cat.World.{u,v} k) where
  tgt : V
  pointRead : (a.one ⟶ tgt) ≃ KellerOneObjectAction85 D Y
  readMap : (a.src ⟶ tgt) → KellerNativeMap85 (K.perf D) Y
  comp : ∀ (j : a.one ⟶ a.src) (g : a.src ⟶ tgt),
    pointRead (j ≫ g) = (a.sourceRead j).post (readMap g)
  keller410 : Y.enhancement.dg.Pretriangulated →
    GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 Y.enhancement.dg) → F.MoritaFibrant tgt

/-- A strict map with prescribed generator action is *constructed
by lifting*, not an input of the source/target contract. We assert
existence, not uniqueness. Equality of the two one-object actions binds
both the original object label and every actual Q element/fibre. -/
def actualKellerStrictLiftFromMoritaFibrancy85 {k : Type u} [Field k]
    {V : Type w} [Category.{h} V] {F : KellerTabuada410ModelFrame85 V}
    {K : Periodic.Cat.Perfect.{u,v} k} {D : AlgebraDG k}
    (a : GenuineKellerRightSource85 F K D) {Y : Periodic.Cat.World.{u,v} k}
    (b : GenuineKellerRightTarget85 a Y) (pre : Y.enhancement.dg.Pretriangulated)
    (kar : GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 Y.enhancement.dg))
    (ψ : KellerOneObjectAction85 D Y) :
    {g : KellerNativeMap85 (K.perf D) Y //
      (show KellerOneObjectAction85 D (K.perf D) from ⟨a.q,a.edge.f⟩).post g = ψ} := by
  let x := b.pointRead.symm ψ
  let sq : CommSq x a.incl (F.terminal.from b.tgt) (F.terminal.from a.src) :=
    ⟨F.terminal.hom_ext _ _⟩
  letI : HasLiftingProperty a.incl (F.terminal.from b.tgt) :=
    F.lifting a.incl a.acyclicCof b.tgt (b.keller410 pre kar)
  refine ⟨b.readMap sq.lift, ?_⟩
  rw [← a.sourcePoint, ← b.comp, sq.fac_left]
  exact b.pointRead.apply_symm_apply ψ

#print axioms actualKellerStrictLiftFromMoritaFibrancy85
end HigherReconstruction.PeifferBar.Adjoined
end