import HigherReconstruction.PaperJoins.Sec051OriginalCentreScalarSupportAndSandwich
import HigherReconstruction.PaperJoins.Sec053UnreducedThetaDenominatorAndDual
import HigherReconstruction.PaperJoins.Sec051ActualStableMarkToLiteralH0CechAndDual

/- The stable cofinal donor is transported through the TWO actual ordinary
marks on its very same fraction map. All hard elaboration is on abstract
rings U,V,A,B, preserving the prescribed phi and the original centres. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open CechSupport
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51 cechKModule51
universe u

section Centre
variable {k : Type u} [Field k]
variable (R S : Type u) [CommRing R] [CommRing S]
variable {A B : Type u} [Ring A] [Algebra R A] [Algebra k A]
    [Ring B] [Algebra S B] [Algebra k B]
    (phi : A ≃ₐ[k] B)

def actualCentrePhiFromAlgebraEquiv51 : Subalgebra.center R A ≃+* Subalgebra.center S B :=
  Subring.centerCongr phi.toRingEquiv

def actualCentrePhiNumeratorFromAlgebraEquiv51 :
    A →ₛₗ[(actualCentrePhiFromAlgebraEquiv51 R S phi).toRingHom] B where
  toFun := phi
  map_add' := phi.map_add
  map_smul' z x := phi.map_mul (z:A) x
end Centre

section Cofinal
variable {k R S U V A B : Type u} [Field k]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [Ring U] [Algebra R U] [Algebra k U] [Ring V] [Algebra S V] [Algebra k V]
    [Ring A] [Algebra R A] [Algebra k A] [Ring B] [Algebra S B] [Algebra k B]
    (t : R) (s : S) (aa : U ≃ₐ[k] A) (bb : V ≃ₐ[k] B) (phi : A ≃ₐ[k] B)
    (a : Loc.H t U ≃ₗ[k] Loc.H t A) (b : Loc.H s V ≃ₗ[k] Loc.H s B)
    (e : Loc.H t U ≃ₗ[k] Loc.H s V)

-- The old stable donor uses theta=(aa.trans phi).trans bb.symm and its
-- same e; the original marks genuinely preserve every fraction and the
-- original base scalars. The returned q is exactly a^-1,e,b.
theorem literalCentreCofinalFromStableMap51
    (ha : ∀ n x, a (Loc.layer t U n x) = Loc.layer t A n (aa x))
    (hb : ∀ n x, b (Loc.layer s V n x) = Loc.layer s B n (bb x))
    (haScalar : ∀ x : R, aa (algebraMap R U x) = algebraMap R A x)
    (hbScalar : ∀ x : S, bb (algebraMap S V x) = algebraMap S B x)
    (cof : ∃ (m : ℕ) (c : Subring.center V),
      (algebraMap S V s)^m =
        ((aa.trans phi).trans bb.symm) (algebraMap R U t) * (c:V) ∧
      (∀ n x, e (Loc.layer t U n x) =
        Loc.layer s V (m*n) ((c:V)^n * ((aa.trans phi).trans bb.symm) x)) ∧
      ∀ x y z, e (Loc.onH t U ((LinearMap.mulLeft R y).comp (LinearMap.mulRight R x)) z) =
        Loc.onH s V ((LinearMap.mulLeft S (((aa.trans phi).trans bb.symm) y)).comp
          (LinearMap.mulRight S (((aa.trans phi).trans bb.symm) x))) (e z)) :
    ∃ (m : ℕ) (c : Subalgebra.center S B),
      (algebraMap S (Subalgebra.center S B) s)^m =
        actualCentrePhiFromAlgebraEquiv51 R S phi
          (algebraMap R (Subalgebra.center R A) t) * c ∧
      ∀ (n : ℕ) (x : A), ((a.symm.trans e).trans b) (Loc.layer t A n x) =
        Loc.layer s B (m*n) (c^n • actualCentrePhiNumeratorFromAlgebraEquiv51 R S phi x) := by
  obtain ⟨m,c0,hclear,layer,_⟩ := cof
  let c : Subalgebra.center S B := Subring.centerCongr bb.toRingEquiv c0
  refine ⟨m,c,?_,?_⟩
  · apply Subtype.ext
    change (algebraMap S B s)^m = phi (algebraMap R A t) * bb (c0:V)
    have hh := congrArg bb hclear
    simp only [map_pow,map_mul,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply] at hh
    rw [hbScalar,haScalar] at hh
    exact hh
  · intro n x
    have back : a.symm (Loc.layer t A n x) = Loc.layer t U n (aa.symm x) := by
      apply a.injective
      rw [a.apply_symm_apply]
      exact ((ha n (aa.symm x)).trans
        (congrArg (Loc.layer t A n) (aa.apply_symm_apply x))).symm
    change b (e (a.symm (Loc.layer t A n x))) =
      Loc.layer s B (m*n) ((bb (c0:V))^n * phi x)
    rw [back,layer]
    calc
      _ = Loc.layer s B (m*n)
          (bb ((c0:V)^n * ((aa.trans phi).trans bb.symm) (aa.symm x))) := hb _ _
      _ = _ := by simp only [map_mul,map_pow,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]
end Cofinal

section Sandwich
variable {k R S A B : Type u} [Field k]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [Ring A] [Algebra R A] [Algebra k A] [Ring B] [Algebra S B] [Algebra k B]
    (t : R) (s : S) (phi : A ≃ₐ[k] B) (q : Loc.H t A → Loc.H s B)

omit [Algebra k R] [Algebra k S] in
theorem literalCentreSandwichFromCofinalMap51
    (cof : ∃ (m : ℕ) (c : Subalgebra.center S B),
      (algebraMap S (Subalgebra.center S B) s)^m =
        actualCentrePhiFromAlgebraEquiv51 R S phi
          (algebraMap R (Subalgebra.center R A) t) * c ∧
      ∀ (n : ℕ) (x : A), q (Loc.layer t A n x) =
        Loc.layer s B (m*n) (c^n • actualCentrePhiNumeratorFromAlgebraEquiv51 R S phi x))
    (a b : A) (z : Loc.H t A) :
    q (Loc.onH t A ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) z) =
      Loc.onH s B ((LinearMap.mulLeft S (phi b)).comp (LinearMap.mulRight S (phi a))) (q z) := by
  obtain ⟨m,c,_,layer⟩ := cof
  obtain ⟨n,x,rfl⟩ := Loc.rep t A z
  rw [Loc.onH_layer,layer n (((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) x),
    layer n x,Loc.onH_layer]
  apply congrArg (Loc.layer s B (m*n))
  change (c:B)^n * phi (b*(x*a)) = phi b * (((c:B)^n * phi x) * phi a)
  have hcb : Commute (c:B) (phi b) := ((Subalgebra.mem_center_iff.mp c.property) (phi b)).symm
  simp only [map_mul]
  calc
    _ = ((c:B)^n * phi b) * (phi x * phi a) := (mul_assoc _ _ _).symm
    _ = (phi b * (c:B)^n) * (phi x * phi a) :=
      congrArg (fun v : B => v * (phi x * phi a)) (hcb.pow_left n).eq
    _ = _ := by simp only [mul_assoc]

#print axioms actualCentrePhiNumeratorFromAlgebraEquiv51
#print axioms literalCentreCofinalFromStableMap51
#print axioms literalCentreSandwichFromCofinalMap51
end Sandwich
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
