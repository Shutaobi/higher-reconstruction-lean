import HigherReconstruction.DiagonalSignedCycles
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
    {x y z m a₀ : Unit} {p q n r t : ℤ}
local notation "B" => (Table.single U)
set_option maxHeartbeats 550000
set_option maxRecDepth 4200


variable (c d : Walk.Cycle (Table.single U) (p+1))

/-- A degree p homotopy between ordinary degree p+1 cocycles.
In degree zero this is the exact Walk.Cohomologous equation. -/
def Rel : Prop :=
  ∃ h : TermsAt B (p-1+1), Walk.Multilinear h ∧
    ∀ {x y : Unit} {n : ℤ} (v : Walk B x y) (w : v.deg+(p-1+1)=n),
      c.terms v (n:=n+1) (by omega) - d.terms v (n:=n+1) (by omega) =
      ((B).hom x y).d n (h v w) - Walk.rhs h v (congrArg (·+1) w)

theorem rel_zero (x y : Walk.Cycle B 0) :
    Rel (p:=-1) x y ↔ Walk.Cohomologous x y := Iff.rfl

theorem difference (u : Walk B x y) (e : u.deg+(p+1)=n) :
    N.encode n (c.terms u e - d.terms u e) =
    symbol (toBar N c - toBar N d) (spell N u) := by
  have a := toBar_reads N c u e
  have b := toBar_reads N d u e
  rw [map_sub,a,b]
  change corestrict _ - corestrict _ = corestrict ((toBar N c).val _ - (toBar N d).val _)
  rw [map_sub]

variable {N c d} {f : TermsAt (Table.single U) (p-1+1)} {F : Co k A}
    (j : Reads N f F)

include j in
theorem Reads.relation :
    (∀ {x y : Unit} {n : ℤ} (v : Walk B x y) (w : v.deg+(p-1+1)=n),
      c.terms v (n:=n+1) (by omega) - d.terms v (n:=n+1) (by omega) =
      ((B).hom x y).d n (f v w) - Walk.rhs f v (congrArg (·+1) w)) ↔
    symbol (toBar N d - toBar N c) = Ordered.defect D (p-1) F := by
  constructor
  · intro h
    apply ext_word
    intro w
    rw [← spell_glyphs N w,← j.defect _ rfl,← difference N d c (glyphs N w) (n:=(glyphs N w).deg+(p-1+1)+1) (by omega)]
    apply congrArg
    exact (neg_inj.mp (by rw [neg_sub,neg_sub];exact h _ rfl))
  · intro h x y n v w
    apply neg_inj.mp
    rw [neg_sub,neg_sub]
    apply N.injective (n+1)
    rw [difference,h]
    exact (j.defect v w).symm

#print axioms rel_zero
#print axioms difference
#print axioms Reads.relation

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
