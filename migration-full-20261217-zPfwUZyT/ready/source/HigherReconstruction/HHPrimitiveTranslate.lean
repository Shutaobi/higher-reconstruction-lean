import HigherReconstruction.HHPrimitiveStage

/-!
# §4: translating an existing strict lift

The signed cochain calculation identifies exactly the allowed
translations of any *given* strict lift. Moreover the change is read
off from the actual coalgebra map, not just from a class in HH.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarStageRestriction
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.BarConcreteLifting
  HigherReconstruction.HHBarMap

universe u
variable {k R A B : Type u} [Field k] [Ring R] [Algebra k R]
  {h : B → ℤ} {q : ℤ} {M : Model k A R}
  {ops' : Arrays k B B} {f : Arrays k A B} {u' : B}
  {D : Actions k R (Top k h q)}

namespace StageData
variable (s : StageData M h q ops' f u')
  (e : Ends M D (corestrict.comp (insertionBar h ops')) (truncateTaylor h (q+1) f))
  (c : Arrays k A B) (lift : IsStrictLift M.g h q M.u M.m ops' f u' c)
  (z : cochains k (Top k h q) M.g M.u (-q))

include e in
/-- A cocycle here is an element of the literal kernel of the
suspended boundary on the allowed corrections, and conversely. -/
theorem correction_closed_iff :
    correction (M := M) z s.deep ∈ ClosedCorrections M.g h q M.u M.m ops' f ↔
      d M D (-q) z = 0 := by
  rw [LinearMap.mem_ker, delta_is_suspended]
  change suspensionBoundary 0 _ h M.b _ (coords (M := M) z) = 0 ↔ _
  rw [correction_sign e s.trunc_grade z s.deep, neg_eq_zero]
  exact ⟨fun hz => coords_injective (M := M) (hz.trans (coords_zero M h q _).symm),
    fun hz => by rw [hz, coords_zero]⟩

include s e lift in
theorem translated_iff :
    IsStrictLift M.g h q M.u M.m ops' f u' (c + coords (M := M) z) ↔
      d M D (-q) z = 0 := by
  let E := primitivesEquivLifts M.g h q M.u M.m ops' f u' s.deep M.nonpos s.nonpos'
    s.bottom s.unit s.unit' M.grade s.grade' s.gf s.empty s.strict.higher s.strict.unit s.compat
  let origin := E.symm ⟨c,lift⟩
  have hc : truncateTaylor h (q+1) f + origin.val.val = c :=
    congrArg Subtype.val (E.apply_symm_apply ⟨c,lift⟩)
  rw [← s.correction_closed_iff e z]
  constructor
  · intro translated
    let y := E.symm ⟨c + coords (M := M) z, translated⟩
    have eq : y.val - origin.val = correction (M := M) z s.deep := by
      apply Subtype.ext
      change (c + coords (M := M) z - truncateTaylor h (q+1) f) -
        (c - truncateTaylor h (q+1) f) = coords (M := M) z
      abel
    rw [← eq]
    exact LinearMap.mem_ker.mpr (by rw [map_sub, y.property, origin.property, sub_self])
  · intro closed
    let x := addClosed M.g h q M.u M.m ops' f ⟨correction (M := M) z s.deep,closed⟩ origin
    have hy := (E x).property
    change IsStrictLift M.g h q M.u M.m ops' f u'
      (truncateTaylor h (q+1) f + (origin.val.val + coords (M := M) z)) at hy
    rwa [← add_assoc, hc] at hy

/-- Evaluating the actual difference on a word with at least one
letter recovers the desired coefficient. This includes the unary
component on every critical letter. -/
theorem translated_difference (w : List A) (hw : w ≠ []) :
    corestrict (expand (c + coords (M := M) z) (word w)) -
    corestrict (expand c (word w)) = out k h q (z.val (word w)) := by
  have ht := LinearMap.congr_fun (corestrict_expand (c + coords (M := M) z)) (word w)
  have hc := LinearMap.congr_fun (corestrict_expand c) (word w)
  simp only [LinearMap.comp_apply,taylor_word] at ht hc
  rw [ht,hc]
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons a w =>
    change c (a::w) + coords (M := M) z (a::w) - c (a::w) = coords (M := M) z (a::w)
    abel

#print axioms correction_closed_iff
#print axioms translated_iff
#print axioms translated_difference
end StageData
end HigherReconstruction.HHPrimitive

