import HigherReconstruction.DiagonalSignedExpand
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


variable (f : TermsAt (Table.single U) (p+1))

theorem final_nil (w : List A) (x : Unit) :
    (glyphs N w).append (.nil x) = glyphs N w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [glyphs,append_cons,ih]

theorem final_cons (w : List A) (i : A) (u : Walk B x y) :
    (glyphs N (w++[i])).append u = (glyphs N w).append (.cons (atom N i) u) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.cons_append,glyphs,append_cons,ih,glyphs,append_cons]

theorem all_inputs (j : Walk.Multilinear f) (u : Walk B x y) (w : List A) :
    literal N f ((glyphs N w).append u) =
      expand N f (spell N ((glyphs N w).append u)) := by
  induction u generalizing w with
  | nil =>
    rw [final_nil,spell_glyphs,expand_word]
    rfl
  | @cons i l q a u ih =>
    apply extend N f j
    intro b c e
    have d : g c+1=q := by
      have s := N.grade b c (by rw [e]; simp [letter₀])
      omega
    subst q
    have k₀ : b = atom N c := N.injective _ (e.trans (enc_atom N c).symm)
    subst b
    have z := ih (w++[c])
    rw [final_cons] at z
    exact z

theorem expands (j : Walk.Multilinear f) : Reads N f (expand N f) := by
  intro x y n w e
  rw [literal_at]
  exact all_inputs N f j w []

theorem round_trip (j : Walk.Multilinear f) :
    @read k A _ g D U N p (expand N f) (weight N f) = @f :=
  Reads.unique (reads N (weight N f)) (expands N f j)

theorem bar_round_trip {F : Co k A} (j : Weight g p F) :
    expand N (read N j) = F :=
  Reads.tensor_unique (expands N _ (Reads.linear (reads N j))) (reads N j)

#print axioms expands
#print axioms round_trip
#print axioms bar_round_trip

end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
