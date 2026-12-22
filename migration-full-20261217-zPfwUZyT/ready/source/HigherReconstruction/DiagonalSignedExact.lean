import HigherReconstruction.DiagonalSignedRelations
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

theorem quotient_iff :
    D.bar.cls p (toBar N c) = D.bar.cls p (toBar N d) ↔ Rel c d := by
  rw [eq_comm,← sub_eq_zero,← map_sub]
  constructor
  · intro h
    obtain ⟨z,hz,eq⟩ := (D.bar.cls_zero _).mp h
    have hw : Weight g (p-1) (corestrict.comp z) :=
      fun w => from_word (hz.grade (word_grade g w))
    refine ⟨read N hw,Reads.linear (reads N hw), (Reads.relation (reads N hw)).mpr ?_⟩
    rw [defect_symbol D hz,eq]
    rfl
  · rintro ⟨h,hh,e⟩
    apply (symbol_exact _).mp
    rw [(Reads.relation (expands N h hh) (c:=c) (d:=d)).mp e, is_exact]
    obtain ⟨z,hz,w⟩ := expand_symbol (weight N h)
    exact ⟨z,hz,(defect_symbol D hz).symm.trans (congrArg (defect D (p-1)) w)⟩

abbrev zeroUp (x : Walk.Cycle B 0) : Walk.Cycle B ((-1:ℤ)+1) := x
abbrev zeroDown (x : Walk.Cycle B ((-1:ℤ)+1)) : Walk.Cycle B 0 := x

/-- In the original degree-zero quotient, with *precisely* the
degree −1 homotopies on Walk and degree −2 coderivations on the bar. -/
theorem degree_zero (x y : Walk.Cycle B 0) :
    D.bar.cls (-1) (toBar N (p:=-1) (zeroUp x)) = D.bar.cls (-1) (toBar N (p:=-1) (zeroUp y)) ↔
      Walk.Cohomologous x y :=
  Iff.trans (quotient_iff N (p:=-1) (zeroUp x) (zeroUp y)) (rel_zero x y)

#print axioms quotient_iff
#print axioms degree_zero

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
