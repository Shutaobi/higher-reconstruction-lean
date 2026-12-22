
import HigherReconstruction.GZLiteralRecognitionOrder
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Ordinary Moser Jacobi Topology
open scoped Classical
universe u
variable {k J K : Type u} [Field k] [Fintype J] [Fintype K]
variable {V : Moser.Series k J} {W : Moser.Series k K}
variable (S : BouquetModel V) (T : BouquetModel W)

def onNativeH0 (φ : (literalJacobi (q:=bouquet J) V).T ≃ₐ[k] (literalJacobi (q:=bouquet K) W).T) :
    (hZeroAlgebra S.E).T ≃ₐ[k] (hZeroAlgebra T.E).T :=
  (h0Jacobi V S.E S.reverse_rule).trans (φ.trans (h0Jacobi W T.E T.reverse_rule).symm)

theorem native_kernels (φ : (literalJacobi (q:=bouquet J) V).T ≃ₐ[k] (literalJacobi (q:=bouquet K) W).T)
    (n : ℕ) (x : HZero S.E) :
    JetQuotient.read pathLength (boundariesZero T.E) n (onNativeH0 S T φ x) = 0 ↔
      JetQuotient.read pathLength (boundariesZero S.E) n x = 0 := by
  rw [← T.old_radical_power_cut,← S.old_radical_power_cut]
  let e := S.oldJacobi.symm.trans ((onNativeH0 S T φ).trans T.oldJacobi)
  have H := (jacPres S.normal).equiv_iff e (S.oldJacobi x) (n+1)
  simpa only [e,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply] using H

theorem native_continuous
    (φ : (literalJacobi (q:=bouquet J) V).T ≃ₐ[k] (literalJacobi (q:=bouquet K) W).T) :
    @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero S.E))
      (JetQuotient.quotientTopology (boundariesZero T.E)) (onNativeH0 S T φ) := by
  letI : TopologicalSpace (HZero S.E) := JetQuotient.quotientTopology (boundariesZero S.E)
  letI : TopologicalSpace (HZero T.E) := JetQuotient.quotientTopology (boundariesZero T.E)
  letI : TopologicalSpace (hZeroAlgebra S.E).T := JetQuotient.quotientTopology (boundariesZero S.E)
  letI : TopologicalSpace (hZeroAlgebra T.E).T := JetQuotient.quotientTopology (boundariesZero T.E)
  letI : TopologicalSpace (JetQuotient.Limit pathLength (boundariesZero S.E)) :=
    JetQuotient.limitTopology pathLength (boundariesZero S.E)
  letI : TopologicalSpace (JetQuotient.Limit pathLength (boundariesZero T.E)) :=
    JetQuotient.limitTopology pathLength (boundariesZero T.E)
  let F := (onNativeH0 S T φ).toLinearEquiv.toLinearMap
  let U := h0JetHomeomorph S.E
  let Z := h0JetHomeomorph T.E
  have hc : Continuous (Z ∘ F ∘ U.symm) := by
    apply point_factor
    intro n
    let r := JetQuotient.read pathLength (boundariesZero S.E) n
    let t := JetQuotient.read pathLength (boundariesZero T.E) n
    have hr : Function.Surjective r := by
      intro y
      obtain ⟨y,rfl⟩ := ((boundariesZero S.E).map (JetQuotient.cut pathLength n)).mkQ_surjective y
      exact ⟨(boundariesZero S.E).mkQ (JetQuotient.extend pathLength n y),
        congrArg _ (JetQuotient.cut_extend pathLength n y)⟩
    let g := fun y => t (F ((hr y).choose))
    refine ⟨n,g,?_⟩
    intro x
    let y := (hr (x.val n)).choose
    have hxy : r (U.symm x) = r y := by
      have e := congrArg (fun z : JetQuotient.Limit pathLength (boundariesZero S.E) => z.val n)
        (U.apply_symm_apply x)
      exact e.trans ((hr (x.val n)).choose_spec.symm)
    have hk : r (U.symm x - y) = 0 := by rw [map_sub,hxy,sub_self]
    have hFk : t (F (U.symm x - y)) = 0 :=
      (native_kernels S T φ n (U.symm x-y)).mpr hk
    change t (F (U.symm x)) = t (F y)
    rw [map_sub,map_sub] at hFk
    exact sub_eq_zero.mp hFk
  have he : Z.symm ∘ (Z ∘ F ∘ U.symm) ∘ U = F := by
    funext x
    change Z.symm (Z (F (U.symm (U x)))) = F x
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  change Continuous F
  rw [← he]
  exact Z.continuous_invFun.comp (hc.comp U.continuous)

include S T in
theorem ordinary_literal_continuous
    (φ : (literalJacobi (q:=bouquet J) V).T ≃ₐ[k] (literalJacobi (q:=bouquet K) W).T) :
    @Continuous _ _ (JetQuotient.quotientTopology (literalJacobiRelations (q:=bouquet J) V))
      (JetQuotient.quotientTopology (literalJacobiRelations (q:=bouquet K) W)) φ := by
  letI : TopologicalSpace (literalJacobi (q:=bouquet J) V).T :=
    JetQuotient.quotientTopology (literalJacobiRelations (q:=bouquet J) V)
  letI : TopologicalSpace (literalJacobi (q:=bouquet K) W).T :=
    JetQuotient.quotientTopology (literalJacobiRelations (q:=bouquet K) W)
  letI : TopologicalSpace (HZero S.E) := JetQuotient.quotientTopology (boundariesZero S.E)
  letI : TopologicalSpace (HZero T.E) := JetQuotient.quotientTopology (boundariesZero T.E)
  letI : TopologicalSpace (hZeroAlgebra S.E).T := JetQuotient.quotientTopology (boundariesZero S.E)
  letI : TopologicalSpace (hZeroAlgebra T.E).T := JetQuotient.quotientTopology (boundariesZero T.E)
  letI : TopologicalSpace (ZeroArray k (gamma (bouquet J)) ⧸ literalJacobiRelations V) :=
    JetQuotient.quotientTopology (literalJacobiRelations (q:=bouquet J) V)
  letI : TopologicalSpace (ZeroArray k (gamma (bouquet K)) ⧸ literalJacobiRelations W) :=
    JetQuotient.quotientTopology (literalJacobiRelations (q:=bouquet K) W)
  let U := h0JacobiHomeomorph V S.E S.reverse_rule
  let Z := h0JacobiHomeomorph W T.E T.reverse_rule
  have e : Z ∘ (onNativeH0 S T φ) ∘ U.symm = φ := by
    funext x
    change h0Jacobi W T.E T.reverse_rule ((h0Jacobi W T.E T.reverse_rule).symm
      (φ (h0Jacobi V S.E S.reverse_rule ((h0Jacobi V S.E S.reverse_rule).symm x)))) = φ x
    rw [AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
  rw [←e]
  exact Z.continuous.comp ((native_continuous S T φ).comp U.continuous_invFun)

def ordinary_literal_homeomorph
    (φ : (literalJacobi (q:=bouquet J) V).T ≃ₐ[k] (literalJacobi (q:=bouquet K) W).T) :
    @Homeomorph (literalJacobi (q:=bouquet J) V).T (literalJacobi (q:=bouquet K) W).T
      (JetQuotient.quotientTopology (literalJacobiRelations (q:=bouquet J) V))
      (JetQuotient.quotientTopology (literalJacobiRelations (q:=bouquet K) W)) :=
  @Homeomorph.mk _ _
    (JetQuotient.quotientTopology (literalJacobiRelations (q:=bouquet J) V))
    (JetQuotient.quotientTopology (literalJacobiRelations (q:=bouquet K) W))
    φ.toEquiv (ordinary_literal_continuous S T φ) (ordinary_literal_continuous T S φ.symm)

#print axioms native_kernels
#print axioms ordinary_literal_homeomorph
end HigherReconstruction.PCDual.GZ.Literal

