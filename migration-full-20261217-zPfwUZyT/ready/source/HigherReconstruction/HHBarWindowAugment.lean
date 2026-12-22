import HigherReconstruction.HHBarWindowTaylor

/-!
# §4: the fixed H⁰ map on all good truncations

The quotient map to R is induced by the zero Postnikov stage, including
when the chosen cutoff *is* zero. The comparison into the dg quotient
intertwines the full twisting cochains to R, not merely the units.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)

open HigherReconstruction.BarStageRestriction

variable (t : Transition E M)


open HigherReconstruction.HHPrimitive
variable {c} {I : Type u} {N : Model k I R} (w : Window E N (c-1))


noncomputable def truncπ (h : c ≤ 0) : P.Trunc c →ₐ[k] R :=
  P.projectHZero.comp (P.truncZero.symm.toAlgHom.comp (P.cutMap h))

theorem truncπ_mk (h : c ≤ 0) (x : Q) : P.truncπ h (P.projCut c x) = P.π x := by
  change P.projectHZero (P.truncZero.symm (P.cutMap h (P.projCut c x))) = P.π x
  rw [cutMap_mk]
  let L := (P.projectHZero.toLinearMap.comp (P.truncZero.symm.toLinearMap.comp
    (P.projCut 0).toLinearMap)) - P.π.toLinearMap
  apply sub_eq_zero.mp
  change L x = 0
  apply P.all_weights (L := LinearMap.ker L) _ x
  intro i hi z hz
  change P.projectHZero (P.truncZero.symm (P.projCut 0 z)) - P.π z = 0
  rcases lt_or_eq_of_le hi with lt|rfl
  · rw [P.projCut_below 0 lt hz,map_zero,map_zero,P.proj_weight lt.ne hz,sub_zero]
  have e := P.truncZero_class ⟨z,hz⟩
  change P.truncZero (P.classZero ⟨z,hz⟩) = P.projCut 0 z at e
  rw [← e,AlgEquiv.symm_apply_apply,projectHZero_class,sub_self]

theorem truncπ_weight (h : c ≤ 0) {i : ℤ} {x : P.Trunc c}
    (hi : i ≠ 0) (hx : x ∈ P.truncW c i) : P.truncπ h x = 0 := by
  obtain ⟨z,hz,rfl⟩ := P.trunc_repr c hx
  rw [truncπ_mk,P.proj_weight hi hz]

theorem truncπ_d (h : c ≤ 0) (x : P.Trunc c) : P.truncπ h (P.truncD c x) = 0 := by
  obtain ⟨z,rfl⟩ := P.projCut_surj c x
  rw [truncD_mk,truncπ_mk,P.π_dQ]

theorem truncπ_windowUnary (h : c ≤ 0) (x : Letters k I) :
    P.truncπ h (P.windowUnary t w x) = N.proj x := by
  change P.truncπ h (P.unaryCut c t (letterStage E c (unary w.j x))) = N.proj x
  rw [unaryCut_stage,truncπ_mk,unaryQ,LinearMap.comp_apply,LinearEquiv.coe_coe,
    P.proj,transition_proj,← transition_proj w.proj,window_pj]

theorem truncπ_windowTaylor (h : c ≤ 0) :
    (P.truncπ h).toLinearMap.comp (P.windowTaylor t w) = N.τ := by
  apply ext_word
  intro z
  rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Model.τ_word]
  match z with
  | [] => rw [windowTaylor_nil,map_zero]
  | [i] =>
    have e := P.windowTaylor_unary t w (Finsupp.single i 1)
    rw [letter_single,one_smul] at e
    rw [e,truncπ_windowUnary]
  | a::b::z =>
    apply P.truncπ_weight h _ (P.windowTaylor_grade t w _)
    have l := degree_le_length N.g N.nonpos (a::b::z)
    simp only [List.length_cons] at l
    omega

#print axioms truncπ_mk
#print axioms truncπ_windowUnary
#print axioms truncπ_windowTaylor
end HigherReconstruction.HHBarMap.DGSide


