import HigherReconstruction.DiagonalDGAClasses
import HigherReconstruction.DiagonalDGADerived

/-!
# Multiplicative realization of restriction on resolved endomorphism classes

The first object is an L-model J, the second an A-injective replacement
of the restriction of J. Composition is the ordinary composition on
each side, and the comparison is determined by its resolution square.
-/
namespace HigherReconstruction.DiagonalDGA
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
universe u v w
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
variable {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
namespace Morphism
variable (α : Morphism φ A L)
open DiagonalClasses
variable {J : ModuleR L.source} (U : Resolution (α.res J))
  (h : Quasi (α.derived J U)) {n m : ℤ}

def restriction (n : ℤ) : H (maps J J) n ≃+ H (maps U.J U.J) n :=
  (reduceH φ (maps J J) n).trans
    ((iso (α.derived J U) h n).trans (iso (out U) (out_quasi U) n).symm).toAddEquiv

include h

theorem restriction_smul (c : k) (x : H (maps J J) n) :
    α.restriction U h n (φ c • x) = c • α.restriction U h n x := by
  let e := (iso (α.derived J U) h n).trans (iso (out U) (out_quasi U) n).symm
  change e (reduceH φ (maps J J) n (φ c • x)) = c • e (reduceH φ (maps J J) n x)
  rw [reduceH_smul,map_smul]

theorem restriction_square (x : H (maps J J) n) :
    onH (out U) n (α.restriction U h n x) =
    onH (α.derived J U) n (reduceH φ (maps J J) n x) :=
  (iso (out U) (out_quasi U) n).apply_symm_apply _

theorem restriction_cls (x : cycles (maps J J) n) (z : cycles (maps U.J U.J) n)
    (e : Represents U ((α.resMaps J J).app n x.val) z.val) :
    α.restriction U h n (cls (maps J J) n x) = cls (maps U.J U.J) n z := by
  apply (onH_bij (out U) (out_quasi U) n).1
  rw [restriction_square,reduceH_cls,onH_cls,onH_cls,cls_eq]
  exact e.2.2

theorem restriction_one : α.restriction U h 0 (idClass J) = idClass U.J := by
  apply restriction_cls
  change Represents U ((α.resMaps J J).app 0 (DiagonalEnriched.one J)) (DiagonalEnriched.one U.J)
  rw [res_identity]
  exact lift_one U

omit h in
theorem restr_rep (x : cycles (maps J J) n) :
    ∃ z : cycles (maps U.J U.J) n, Represents U ((α.resMaps J J).app n x.val) z.val := by
  have hx := (onCycles (α.resMaps J J) n (reduceCycle φ x)).property
  obtain ⟨z,hz⟩ := lift_exists U _ hx
  exact ⟨⟨z,hz.2.1⟩,hz⟩

theorem restriction_mul (x : H (maps J J) n) (y : H (maps J J) m) :
    α.restriction U h (n+m) (mult x y) =
    mult (α.restriction U h n x) (α.restriction U h m y) := by
  obtain ⟨x,rfl⟩ := (exacts (maps J J) n).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (maps J J) m).mkQ_surjective y
  obtain ⟨z,hz⟩ := restr_rep α U x
  obtain ⟨w,hw⟩ := restr_rep α U y
  rw [mult_cls,restriction_cls α U h x z hz,restriction_cls α U h y w hw,mult_cls]
  apply restriction_cls
  change Represents U ((α.resMaps J J).app _ (times rfl x.val y.val)) (times rfl z.val w.val)
  rw [res_times]
  exact lift_times U rfl hz hw

#print axioms restriction
#print axioms restriction_square
#print axioms restriction_smul
#print axioms restriction_one
#print axioms restriction_mul
end Morphism
end
end HigherReconstruction.DiagonalDGA
