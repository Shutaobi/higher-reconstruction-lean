import HigherReconstruction.PeifferAdjoin

/-!
§8. An isomorphism of the **marked** endomorphism algebras of two
descriptions of one resolution carries the whole supported-generator
quotient, not just its cokernel in degree zero. Work before any choice of
period or any Hochschild representative.
-/
noncomputable section
namespace HigherReconstruction.HAdjoin.Data

variable {k Λ Γ : Type*} [Field k] [Ring Λ] [Algebra k Λ] [Ring Γ] [Algebra k Γ]
  (X : Data k Λ) (Y : Data k Γ) (f : Λ ≃ₐ[k] Γ) (e : f X.e = Y.e)

def carrySections : X.Q →ₐ[k] Y.Q :=
  X.eval (Y.i.comp f.toAlgHom) Y.hc
    (by change Y.i (f X.e) * Y.hc = Y.hc; rw [e,Y.eh])
    (by change Y.hc * Y.i (f X.e) = Y.hc; rw [e,Y.he])

theorem carrySections_i (a : Λ) :
    X.carrySections Y f e (X.i a) = Y.i (f a) :=
  X.eval_i (Y.i.comp f.toAlgHom) Y.hc _ _ a

theorem carrySections_h :
    X.carrySections Y f e X.hc = Y.hc :=
  X.eval_hc (Y.i.comp f.toAlgHom) Y.hc _ _

theorem carrySections_dg (q : X.Q) :
    Y.sign (X.carrySections Y f e q) = X.carrySections Y f e (X.sign q) ∧
    Y.d (X.carrySections Y f e q) = X.carrySections Y f e (X.d q) :=
  X.dg_eval (Y.i.comp f.toAlgHom) Y.hc
    (by change Y.i (f X.e) * Y.hc = Y.hc; rw [e,Y.eh])
    (by change Y.hc * Y.i (f X.e) = Y.hc; rw [e,Y.he])
    Y.sign Y.d Y.leibniz (fun a => Y.sign_i (f a)) Y.sign_h
    (fun a => Y.d_i (f a)) (by change Y.d Y.hc = Y.i (f X.e); rw [e,Y.d_h]) q

theorem carrySections_degree {n : ℕ} {q : X.Q} (hq : q ∈ X.piece n) :
    X.carrySections Y f e q ∈ Y.piece n :=
  X.eval_homogeneous (Y.i.comp f.toAlgHom) Y.hc
    (by change Y.i (f X.e) * Y.hc = Y.hc; rw [e,Y.eh])
    (by change Y.hc * Y.i (f X.e) = Y.hc; rw [e,Y.he])
    Y.piece (fun ha hb => Y.piece_mul ha hb) (fun a => Y.i_mem (f a)) Y.h_mem hq

theorem carrySections_inv (g : Γ ≃ₐ[k] Λ) (m : g Y.e = X.e)
    (h : Function.LeftInverse g f) :
    (Y.carrySections X g m).comp (X.carrySections Y f e) = AlgHom.id k X.Q := by
  apply X.hom_ext
  · intro a
    change Y.carrySections X g m (X.carrySections Y f e (X.i a)) = X.i a
    rw [carrySections_i,carrySections_i,h a]
  · change Y.carrySections X g m (X.carrySections Y f e X.hc) = X.hc
    rw [carrySections_h,carrySections_h]

def carrySectionsEquiv : X.Q ≃ₐ[k] Y.Q :=
  let m : f.symm Y.e = X.e := f.symm_apply_eq.mpr e.symm
  AlgEquiv.ofAlgHom (X.carrySections Y f e) (Y.carrySections X f.symm m)
    (Y.carrySections_inv X f.symm m f e f.apply_symm_apply)
    (X.carrySections_inv Y f e f.symm m f.symm_apply_apply)

#print axioms carrySections_i
#print axioms carrySections_h
#print axioms carrySections_dg
#print axioms carrySections_degree
#print axioms carrySectionsEquiv
end HigherReconstruction.HAdjoin.Data
