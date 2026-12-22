import HigherReconstruction.DiagonalBRTVBoundedQuotientInnerMergeTwo

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open scoped TensorProduct DirectSum
open BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

def concatBlockTransport31 {m n : ℕ} {p q : ℤ} (en : m = n) (ed : p = q) :
    (block k K A m B p : Type (u+1)) →ₗ[k] (block k K A n B q : Type (u+1)) := by
  subst n
  subst q
  exact LinearMap.id

theorem concatBlockTransport31_layerIn {m n : ℕ} {p q r s : ℤ}
    (en : m = n) (ed : p = q) (er : r = s)
    (X : {Y : BoundedCoh R // K Y}) (g : Homogeneous X.val B (p+1-r))
    (v : (block k K A m X.val r : Type (u+1))) :
    concatBlockTransport31 k K (congrArg Nat.succ en) ed
      (layerIn k K m p (X,r) (ULift.up g ⊗ₜ[k] v)) =
    layerIn k K n q (X,s)
      (ULift.up (regrade (congrArg₂ (fun (a b : ℤ) => a+1-b) ed er) g) ⊗ₜ[k]
        concatBlockTransport31 k K en er v) := by
  cases en
  cases ed
  cases er
  change layerIn k K m p (X,r) (ULift.up g ⊗ₜ[k] v) =
    layerIn k K m p (X,r) (ULift.up (regrade rfl g) ⊗ₜ[k] v)
  rw [regrade_refl_word]

theorem concatHomTransport31_trans {p q r : ℤ} (e : p = q) (e' : q = r)
    (g : Homogeneous A B p) :
    regrade e' (regrade e g) = regrade (e.trans e') g := by
  cases e
  cases e'
  simp only [regrade_refl_word]

#print axioms concatBlockTransport31
#print axioms concatBlockTransport31_layerIn
#print axioms concatHomTransport31_trans
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
