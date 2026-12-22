import HigherReconstruction.DiagonalWalkTheory
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Hoch
universe r s t
variable {T : Type s} {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T}


open Table.Graph Table.Walk

def attach {C : Category.{u,v,0} k} {D : Category.{u,v,w} k}
    (F : C.dg.Embedding D.dg) : Category.{u,v,w} k := ⟨C.Obj ⊕ D.Obj,glue F⟩

/-- The standard comparison for two sizes of object sets. The
additional invertibility clause is exactly the target side of
Keller's triangular graph for a quasi-fully-faithful functor.
Every arrow here is a *full* inclusion on the cochain side. -/
structure Panels (k : Type u) [Field k] where
  large : Theory.{u,v,w,0} k
  small : Theory.{u,v,0,w} k
  across : ∀ {C : Category.{u,v,0} k} {D : Category.{u,v,w} k}
    (F : C.dg.Embedding D.dg) (q : Total F),
    FullMap F q (small.atCat C) (large.atCat D)
  quasi : ∀ {C : Category.{u,v,0} k} {D : Category.{u,v,w} k}
    (F : C.dg.Embedding D.dg),
    (large.restrict (C:=D) (D:=attach (C:=C) (D:=D) F)
      (right F) (right_total F)).run.Bij

def solo (B : DiagonalDGA.Algebra.{u,v} k) : Category.{u,v,0} k := ⟨Unit,Table.single B⟩

variable {B : DiagonalDGA.Algebra.{u,v} k}
    {V : Values.{u,t} k} (P : Model.{u,v,0,w} (Table.single B))

/-- A frame identifies the matrix Hochschild model with the
one-object dg-category model. The only compatibility is read on
individual homogeneous tensors, before taking cohomology. -/
structure Decoder (P : Model.{u,v,0,w} (Table.single B))
    (V : Values.{u,t} k) (E : Type s) (cls : E → V.X (-1))
    (read : E → Terms.Output B.c) where
  run : Transfer P.groups V
  bij : run.Bij
  rep : Cycle (Table.single B) 0 → E
  literal : ∀ x, read (rep x) = x.output ()
  quotient : ∀ x, run.run (-1) (P.cls x) = cls (rep x)

#check Panels
#check Decoder
end Hoch
end HigherReconstruction.PointRecovery.Morita
end
