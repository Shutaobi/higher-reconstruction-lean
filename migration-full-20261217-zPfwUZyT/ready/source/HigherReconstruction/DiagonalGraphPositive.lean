import HigherReconstruction.DiagonalGraphMono
import HigherReconstruction.HHBarCharNil

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Terms
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : Frame D U)
set_option maxHeartbeats 900000


/-- With no nonempty Taylor coefficients, the actual coderivation
is a constant insertion, including all Koszul signs. -/
theorem strict_Taylor (z : D.bar.cycles (-1))
    (h : ∀ d, d ≠ [] → ∀ x : Inputs U.c d, F.Taylor z d x = 0) :
    D.bar.Strict z := by
  have hz : Form g (-1) z.val := z.property.1
  let t := corestrict (z.val 1)
  have ht : Form g (-1) (put g (-1) t) := put_form _ _ _ (by
    rw [show t = corestrict (z.val 1) from rfl,hz.empty]
    exact hz.empty_grade)
  refine ⟨t,BarCoderivation.Relative.ext hz.2 ht.2 rfl (signOp_one _ _) ?_⟩
  apply ext_word
  intro w
  change corestrict (z.val (word w)) = corestrict (put g (-1) t (word w))
  rw [put_read]
  cases w with
  | nil => rw [word_nil,map_one (counit k A),one_smul]
  | cons i w =>
    rw [counit_word,zero_smul]
    obtain ⟨d,x,hx⟩ := F.basis_word w
    obtain ⟨u,hu⟩ := F.get (atom_grade g i)
    have q := F.Taylor_encode z ((g i+1)::d) (u,x)
    rw [h _ (List.cons_ne_nil _ _) _,map_zero] at q
    have he : F.letters ((g i+1)::d) (u,x) = word (i::w) := by
      change letter (F.encode _ u) * F.letters d x = _
      rw [hu,hx,letter₀,letter_single,one_smul,← word_append];rfl
    rw [he] at q
    exact q.symm

#print axioms strict_Taylor
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
