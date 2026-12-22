import HigherReconstruction.PeifferPresentation

/-! Arity one on the actual ordinary h-adjoined quotient. The degree zero
section is the prescribed existing crossed-extension section, not another
choice of the degree-zero labels. No higher Taylor coefficient is used. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined

open HHPrimitive HHBarMap.DGSide
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ)

abbrev MarkedFullCycle31 (n : ℤ) :=
  At.cycles (full W).W (full W).d n

def markedFullCycleClass31 (n : ℤ) :
    MarkedFullCycle31 W n →ₗ[k] COS.H (full W) n :=
  (At.boundaries (full W).W (full W).d n).mkQ

private theorem markedFullSection_exists31 (n : ℤ) :
    ∃ r : COS.H (full W) n →ₗ[k] MarkedFullCycle31 W n,
      (markedFullCycleClass31 W n).comp r = LinearMap.id :=
  (markedFullCycleClass31 W n).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))

def markedFullSection31 (n : ℤ) :
    COS.H (full W) n →ₗ[k] MarkedFullCycle31 W n :=
  (markedFullSection_exists31 W n).choose

theorem markedFullSection_read31 (n : ℤ) (x : COS.H (full W) n) :
    markedFullCycleClass31 W n (markedFullSection31 W n x) = x :=
  LinearMap.congr_fun (markedFullSection_exists31 W n).choose_spec x

def markedFullCoeffCycle31 : Λ →ₗ[k] MarkedFullCycle31 W 0 :=
  W.i.toLinearMap.codRestrict _ (by
    intro a
    refine ⟨?_, ?_⟩
    · change W.i a ∈ W.signedPiece 0
      rw [W.signed_nonpos le_rfl]
      exact W.i_mem a
    · change W.d (W.i a) = 0
      exact W.d_i a)

theorem markedFullCoeffCycle_class31 (a : Λ) :
    fullH0 W (markedFullCycleClass31 W 0 (markedFullCoeffCycle31 W a)) =
      W.words.fragment.q a :=
  (fullH0_mk W (markedFullCoeffCycle31 W a)).trans (aug_coeff W a)

variable (c : (balanced W).Choice)

def markedFullZeroSection31 :
    COS.H (full W) 0 →ₗ[k] MarkedFullCycle31 W 0 :=
  (markedFullCoeffCycle31 W).comp (c.σ.comp (fullH0 W).toLinearMap)

theorem markedFullZeroSection_read31 (x : COS.H (full W) 0) :
    markedFullCycleClass31 W 0 (markedFullZeroSection31 W c x) = x := by
  apply (fullH0 W).injective
  exact (markedFullCoeffCycle_class31 W (c.σ (fullH0 W x))).trans (c.lift _)

theorem markedFullZeroSection_unit31 :
    markedFullZeroSection31 W c (markedFullCycleClass31 W 0 (markedFullCoeffCycle31 W 1)) =
      markedFullCoeffCycle31 W 1 := by
  have he : fullH0 W (markedFullCycleClass31 W 0 (markedFullCoeffCycle31 W 1)) = 1 :=
    (markedFullCoeffCycle_class31 W 1).trans (map_one W.words.fragment.q)
  change markedFullCoeffCycle31 W
    (c.σ (fullH0 W (markedFullCycleClass31 W 0 (markedFullCoeffCycle31 W 1)))) = _
  rw [he, c.unital]

/-- A cycle-valued degreewise chain map from literal cohomology with zero
differential. Its class is the identity and it preserves the actual unit. -/
def markedFullUnary31 (n : ℤ) : COS.H (full W) n →ₗ[k] MarkedFullCycle31 W n :=
  if hn : n = 0 then hn.symm ▸ markedFullZeroSection31 W c
  else markedFullSection31 W n

theorem markedFullUnary_read31 (n : ℤ) (x : COS.H (full W) n) :
    markedFullCycleClass31 W n (markedFullUnary31 W c n x) = x := by
  by_cases hn : n = 0
  · subst n
    simpa only [markedFullUnary31, dif_pos rfl] using markedFullZeroSection_read31 W c x
  · simpa only [markedFullUnary31, dif_neg hn] using markedFullSection_read31 W n x

theorem markedFullUnary_unit31 :
    markedFullUnary31 W c 0 (markedFullCycleClass31 W 0 (markedFullCoeffCycle31 W 1)) =
      markedFullCoeffCycle31 W 1 := by
  simpa only [markedFullUnary31, dif_pos rfl] using markedFullZeroSection_unit31 W c

theorem markedFullUnary_closed31 (n : ℤ) (x : COS.H (full W) n) :
    (full W).d (markedFullUnary31 W c n x).val = 0 :=
  (markedFullUnary31 W c n x).property.2

#print axioms markedFullSection_read31
#print axioms markedFullCoeffCycle_class31
#print axioms markedFullUnary_read31
#print axioms markedFullUnary_unit31
#print axioms markedFullUnary_closed31
end HigherReconstruction.PeifferBar.Adjoined
