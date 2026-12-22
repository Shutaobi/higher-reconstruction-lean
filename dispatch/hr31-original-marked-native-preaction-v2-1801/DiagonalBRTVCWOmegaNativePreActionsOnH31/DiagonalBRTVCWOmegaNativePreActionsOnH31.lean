import HigherReconstruction.DiagonalBRTVCWOmegaOrdinaryInterchange31

/-! The actual full SY cohomology with fixed target is contravariant
on literal native bounded complexes and their literal chain maps.
The proof is evaluated on the same cycles and quotient boundaries. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre

open DiagonalTower (Chain)
open DiagonalClasses (H cls exacts onH onH_cls)
open BoundedSingularHom (cochain Limit j)
open BoundedSingularPreStage (pre)
open OmegaTargetShift31 (ordinaryPre_comp31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C T : BoundedCoh R}

theorem ordinaryPre_id_full31 (q : ℤ) (x : Limit k A T q) :
    preLimit k (A:=A) (B:=A) (C:=T) (Chain.id A.cochain) q x = x := by
  have h : preLimit k (A:=A) (B:=A) (C:=T) (Chain.id A.cochain) q = LinearMap.id := by
    apply Module.DirectLimit.hom_ext
    intro t
    apply LinearMap.ext
    intro a
    change preLimit k (A:=A) (B:=A) (C:=T) (Chain.id A.cochain) q (j k A T q t a) = j k A T q t a
    rw [pre_j]
    apply congrArg (j k A T q t)
    funext p i
    exact (congrArg (fun g => (a p i).comp g) (atStage_id k (M:=A.term i) p)).trans
      (LinearMap.comp_id _)
  exact LinearMap.congr_fun h x

theorem ordinaryPre_id_H31 (q : ℤ) (x : H (cochain k A T) q) :
    onH (preFullChain k (A:=A) (B:=A) (C:=T) (Chain.id A.cochain)) q x = x := by
  obtain ⟨a,rfl⟩ := (exacts (cochain k A T) q).mkQ_surjective x
  change onH (preFullChain k (A:=A) (B:=A) (C:=T) (Chain.id A.cochain)) q
      (cls (cochain k A T) q a) = cls (cochain k A T) q a
  rw [onH_cls]
  apply congrArg (cls (cochain k A T) q)
  exact Subtype.ext (ordinaryPre_id_full31 k q a.val)

theorem ordinaryPre_comp_H31 (f : Chain A.cochain B.cochain) (g : Chain B.cochain C.cochain)
    (q : ℤ) (x : H (cochain k C T) q) :
    onH (preFullChain k (A:=A) (B:=B) (C:=T) f) q
        (onH (preFullChain k (A:=B) (B:=C) (C:=T) g) q x) =
      onH (preFullChain k (A:=A) (B:=C) (C:=T) (Chain.comp g f)) q x := by
  obtain ⟨a,rfl⟩ := (exacts (cochain k C T) q).mkQ_surjective x
  change onH (preFullChain k (A:=A) (B:=B) (C:=T) f) q
        (onH (preFullChain k (A:=B) (B:=C) (C:=T) g) q (cls (cochain k C T) q a)) =
      onH (preFullChain k (A:=A) (B:=C) (C:=T) (Chain.comp g f)) q (cls (cochain k C T) q a)
  simp only [onH_cls]
  apply congrArg (cls (cochain k A T) q)
  exact Subtype.ext (ordinaryPre_comp31 k f g q a.val)

#print axioms ordinaryPre_id_full31
#print axioms ordinaryPre_id_H31
#print axioms ordinaryPre_comp_H31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
end
