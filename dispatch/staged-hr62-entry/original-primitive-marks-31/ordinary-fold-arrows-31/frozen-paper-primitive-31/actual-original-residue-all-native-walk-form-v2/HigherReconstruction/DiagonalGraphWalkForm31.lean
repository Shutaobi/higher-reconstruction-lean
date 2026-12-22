import HigherReconstruction.DiagonalWalkCoeffs

/-! A constructive normal form of each literal native graph walk.
A forbidden letter is retained as the very same letter in the
original typed prefix/suffix, not quotiented out in the word type. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
universe u v w a
variable {k : Type u} [Field k] {S : Type w} {T : Type a}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}

inductive WalkForm31 (F : L.Embedding M) : S ⊕ T → S ⊕ T → Type (max v w a)
  | pureLeft {x y : S} (W : Table.Walk L x y) : WalkForm31 F (.inl x) (.inl y)
  | pureRight {x y : T} (W : Table.Walk M x y) : WalkForm31 F (.inr x) (.inr y)
  | mixed {x b : T} {s y : S} {p : ℤ}
      (P : Table.Walk L s y) (c : (M.hom b (F.obj s)).X p)
      (U : Table.Walk M x b) : WalkForm31 F (.inr x) (.inl y)
  | forbidden {x y : S ⊕ T} {s : S} {t : T} {p : ℤ}
      (P : Table.Walk (glue F) (.inr t) y)
      (c : ((glue F).hom (.inl s) (.inr t)).X p)
      (U : Table.Walk (glue F) x (.inl s)) : WalkForm31 F x y

variable (F : L.Embedding M)

def WalkForm31.read31 {x y : S ⊕ T} (W : WalkForm31 F x y) :
    Table.Walk (glue F) x y := by
  cases W with
  | pureLeft W => exact W.map (left F)
  | pureRight W => exact W.map (right F)
  | @mixed x b s y p P c U =>
    let E : Table.Walk (glue F) (.inr x) (.inl s) :=
      Table.Walk.cons (L:=glue F) (y:=Sum.inr b) (z:=Sum.inl s) (p:=p)
        (show ((glue F).hom (.inr b) (.inl s)).X p from c) (U.map (right F))
    exact (P.map (left F)).append E
  | @forbidden x y s t p P c U => exact P.append (Table.Walk.cons (p:=p) c U)

def WalkForm31.nil31 (x : S ⊕ T) :
    {d : WalkForm31 F x x // WalkForm31.read31 F d = Table.Walk.nil (L:=glue F) x} := by
  cases x with
  | inl x => exact ⟨.pureLeft (Table.Walk.nil x), rfl⟩
  | inr x => exact ⟨.pureRight (Table.Walk.nil x), rfl⟩

def WalkForm31.prepend31 {x y z : S ⊕ T} {p : ℤ}
    (c : ((glue F).hom y z).X p) (W : WalkForm31 F x y) :
    {d : WalkForm31 F x z //
      WalkForm31.read31 F d = Table.Walk.cons (p:=p) c (WalkForm31.read31 F W)} := by
  cases W with
  | @pureLeft x y W =>
    cases z with
    | inl z => exact ⟨.pureLeft (Table.Walk.cons (p:=p) c W), rfl⟩
    | inr z => exact ⟨.forbidden (p:=p) (Table.Walk.nil (L:=glue F) (Sum.inr z)) c (W.map (left F)), rfl⟩
  | @pureRight x y W =>
    cases z with
    | inl z => exact ⟨.mixed (p:=p) (Table.Walk.nil z) c W, rfl⟩
    | inr z => exact ⟨.pureRight (Table.Walk.cons (p:=p) c W), rfl⟩
  | @mixed x b s y q P d U =>
    cases z with
    | inl z => exact ⟨.mixed (p:=q) (Table.Walk.cons (p:=p) c P) d U, rfl⟩
    | inr z =>
      exact ⟨.forbidden (p:=p) (Table.Walk.nil (L:=glue F) (Sum.inr z)) c
        (WalkForm31.read31 F (WalkForm31.mixed (F:=F) (p:=q) P d U)), rfl⟩
  | @forbidden x y s t q P d U =>
    exact ⟨.forbidden (p:=q) (Table.Walk.cons (p:=p) c P) d U, rfl⟩

#print axioms WalkForm31.read31
#print axioms WalkForm31.prepend31
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
