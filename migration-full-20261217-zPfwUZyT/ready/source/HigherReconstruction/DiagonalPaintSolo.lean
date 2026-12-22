import HigherReconstruction.DiagonalPaintMono
import HigherReconstruction.DiagonalWalkPanels

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights
open Prism
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {W : Prism.Odd D} {t : k}
    {B : Table.{u,max u v,0} k Bool} {x y z m : Bool}
    {p q n : ℤ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4000


namespace MonoObject
variable {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
open Table.Walk PointRecovery.Morita.Hoch
universe r

/-- Two labels for a single dg algebra, both in the undeformed fibre. -/
def doubled (U : DiagonalDGA.Algebra.{u,max u v} k) :=
  (Table.single U).full (fun _ : Bool => ())

def fold (U : DiagonalDGA.Algebra.{u,max u v} k) : (doubled U).Embedding (Table.single U) :=
  ⟨fun _ => (),Table.identity _⟩

theorem total (U : DiagonalDGA.Algebra.{u,max u v} k) : Total (fold U) :=
  fun _ _ _ => Function.bijective_id

def absent (D : RawDG k g) : Prism.Odd D where
  x := 0
  grade := by simp [Grade]
  closed := map_zero _
  central a := by rw [map_zero,LinearMap.zero_apply,map_zero]

def plain : Palette (doubled U) (absent D) 0 where
  enc _ _ := N.encode
  grade x := N.grade x
  inj _ _ := N.injective
  onto _ _ _ _ h := N.onto h
  mul e x y := N.mul e x y
  deriv x := by rw [zero_smul,add_zero];exact N.d x

variable (c : Cycle (Table.single U) 0)
def symbolAt := ((plain N).cocycle (Cycle.restrict (total U) c)).atObj false

theorem symbolAt_eq : N.Taylor (symbolAt N c) = c.output () := by
  have h := (plain N).colorAlong N false (Chain.id U.c)
    (fun _ _ => rfl) (Cycle.restrict (total U) c)
  exact (Terms.Along.ident h).trans
    (Terms.Along.ident (Cycle.restrict_output (total U) c false))

theorem symbol_unique (z : D.bar.cycles (-1)) :
    z = symbolAt N c ↔ N.Taylor z = c.output () := by
  rw [← symbolAt_eq N c,(N.Taylor_inj.eq_iff)]

#print axioms plain
#print axioms symbolAt_eq
#print axioms symbol_unique

end MonoObject
end HigherReconstruction.Characteristic.DiagonalBar.Paint
end
