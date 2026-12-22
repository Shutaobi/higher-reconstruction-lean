import HigherReconstruction.DiagonalBRTVBoundedQuotientWordD31
import HigherReconstruction.DiagonalBRTVBoundedQuotientPureOne
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded
import HigherReconstruction.DiagonalBRTVQuotientModel

/-!
The literal unit and literal epsilon on the bounded zero stalk. In a
given target, an H-zero vanishing identity is insufficient to match
these two literal arrows by linear maps preserving the differential.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct
open BoundedCoh
open SYStalk.StalkBounded (object)
open PointRecovery.Morita (Category)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) (M : Coh R)

local notation "Z" => object M

theorem subStalk_idHom_zero31 (hs : Subsingleton M.M) : idHom Z = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  have hsub : Subsingleton ((object M).cochain.X i) := by
    change Subsingleton ((SYStalk.StalkComplex.single M).X i)
    by_cases hi : i=0
    · rw [hi]
      exact hs
    · exact SYStalk.StalkComplex.nonzero_degree_trivial M i hi
  change x = 0
  exact @Subsingleton.elim _ hsub _ _

theorem subStalk_word_unit_zero31 (hs : Subsingleton M.M) : zeroWord k K (idHom Z) = 0 := by
  change wordIn k K (A:=Z) (B:=Z) 0 0 (ULift.up (idHom Z)) = 0
  rw [subStalk_idHom_zero31 M hs]
  change wordIn k K (A:=Z) (B:=Z) 0 0 0 = 0
  exact map_zero _

/-- The original identity--epsilon--identity word on this same stalk. -/
abbrev subStalkLiteralEpsilon31 (hK : K Z) : Word k K Z Z (-1) :=
  wordIn k K 1 (-1) (onePure k K (A:=Z) (B:=Z) (-1)
    ((⟨Z,hK⟩ : {A : BoundedCoh R // K A}), (0:ℤ)) (idHom Z) (idHom Z))

theorem subStalk_literal_epsilon_zero31 (hs : Subsingleton M.M) (hK : K Z) :
    subStalkLiteralEpsilon31 k K M hK = 0 := by
  let i : OneIdx K := (⟨Z,hK⟩,0)
  change wordIn k K (A:=Z) (B:=Z) 1 (-1) (layerIn k K (A:=Z) (B:=Z) 0 (-1) i
    (ULift.up (idHom Z) ⊗ₜ[k] ULift.up (idHom Z))) = 0
  rw [subStalk_idHom_zero31 M hs]
  change wordIn k K (A:=Z) (B:=Z) 1 (-1) (layerIn k K (A:=Z) (B:=Z) 0 (-1) i
    (0 ⊗ₜ[k] 0)) = 0
  simp only [TensorProduct.zero_tmul, map_zero]

theorem subStalk_literal_epsilon_d31 (hs : Subsingleton M.M) (hK : K Z) :
    wordD31 k K (-1) (subStalkLiteralEpsilon31 k K M hK) = zeroWord k K (idHom Z) := by
  rw [subStalk_literal_epsilon_zero31 k K M hs hK, subStalk_word_unit_zero31 k K M hs, map_zero]

variable {S : Category.{u,u,u+1} k} (P : Projection R S)

local notation "T₀" => S.dg.hom (P.atModule M) (P.atModule M)

/-- Compare only the two indicated degrees in the given target. Even
when a target primitive is supplied, the literal zero source generator
can match that specified primitive only when it is itself zero. -/
theorem subStalk_target_edge_with_epsilon_iff31 (hs : Subsingleton M.M) (hK : K Z)
    (h : (T₀).X (-1)) (hd : (T₀).d (-1) h = S.dg.id (P.atModule M)) :
    (∃ (Fminus : Word k K Z Z (-1) →ₗ[k] (T₀).X (-1))
       (Fzero : Word k K Z Z 0 →ₗ[k] (T₀).X 0),
      (∀ w, Fzero (wordD31 k K (-1) w) = (T₀).d (-1) (Fminus w)) ∧
      Fzero (zeroWord k K (idHom Z)) = S.dg.id (P.atModule M) ∧
      Fminus (subStalkLiteralEpsilon31 k K M hK) = h) ↔ h = 0 := by
  constructor
  · rintro ⟨Fminus, _Fzero, _hcomm, _hunit, heps⟩
    rw [subStalk_literal_epsilon_zero31 k K M hs hK, map_zero] at heps
    exact heps.symm
  · intro hh
    have hunit : S.dg.id (P.atModule M) = 0 := by
      rw [hh, map_zero] at hd
      exact hd.symm
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · intro w
      simp only [LinearMap.zero_apply, map_zero]
    · rw [LinearMap.zero_apply, hunit]
    · rw [LinearMap.zero_apply, hh]

#print axioms subStalk_idHom_zero31
#print axioms subStalk_word_unit_zero31
#print axioms subStalk_literal_epsilon_zero31
#print axioms subStalk_literal_epsilon_d31
#print axioms subStalk_target_edge_with_epsilon_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
