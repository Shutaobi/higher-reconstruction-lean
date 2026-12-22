import HigherReconstruction.DiagonalBRTVCWOmegaActualHZeroCategory31
import HigherReconstruction.DiagonalBRTVCWOmegaActualPreBijective31

/-! The original native Θ functor lands in the very same actual
SY H⁰ category and inverts all native perfect-cone generators.
The reflection of invertibility is by actual composition in H⁰.
It therefore descends through the already defined qAc and qPerf31.
This is an ordinary category descent, not a dg quasi-equivalence. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory
open DiagonalTower (Chain)
open DiagonalClasses (H onH)
open BoundedCoh
open BoundedSingularHom (cochain CW73FirstDerivedHomInvariant31)
open BoundedSingularPre (preFullChain)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

private theorem syIsIso_of_precomp_bij31 {C : Type v} [Category.{w} C] {X Y : C}
    (f : X ⟶ Y) (h : ∀ T : C, Function.Bijective (fun g : Y ⟶ T => f ≫ g)) :
    IsIso f := by
  obtain ⟨g,hg⟩ := (h X).surjective (𝟙 X)
  change f ≫ g = 𝟙 X at hg
  have hh : g ≫ f = 𝟙 Y := by
    apply (h Y).injective
    change f ≫ (g ≫ f) = f ≫ 𝟙 Y
    rw [← Category.assoc,hg,Category.id_comp,Category.comp_id]
  exact ⟨⟨g,hg,hh⟩⟩

theorem nativeThetaHZero_inverts_perfect31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    (perfectCone31 R).IsInvertedBy (nativeThetaHZeroFunctor31 k) := by
  intro A B f hf
  apply syIsIso_of_precomp_bij31
  intro T
  let F := nativeThetaHZeroFunctor31 (R:=R) k
  have h : (fun g : F.obj B ⟶ T => F.map f ≫ g) =
    (fun g : H (cochain k B T.native) 0 =>
      onH (preFullChain k (A:=A) (B:=B) (C:=T.native)
        (show Chain A.cochain B.cochain from f)) 0 g) := by
    funext g
    exact nativeThetaHZero_pre31 k f T.native g
  change Function.Bijective (fun g : F.obj B ⟶ T => F.map f ≫ g)
  rw [h]
  exact nativeSYActualPre_bijective31 k hCW T.native f hf

theorem nativeThetaHZero_inverts_quasi31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    (quasiIso R).IsInvertedBy (nativeThetaHZeroFunctor31 k) := by
  intro A B f hf
  exact nativeThetaHZero_inverts_perfect31 k hCW f (quasiIso_le_perfectCone31 R f hf)

def nativeThetaHZeroAfterAc31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    FirstDerived R ⥤ ActualSYHZeroObj31 k R :=
  qAcLift (nativeThetaHZeroFunctor31 k) (nativeThetaHZero_inverts_quasi31 k hCW)

theorem nativeThetaHZeroAfterAc_inverts31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    (perfectCone31 R).IsInvertedBy (qAc R ⋙ nativeThetaHZeroAfterAc31 k hCW) := by
  have h : qAc R ⋙ nativeThetaHZeroAfterAc31 k hCW = nativeThetaHZeroFunctor31 k :=
    qAc_lift_fac (nativeThetaHZeroFunctor31 k) (nativeThetaHZero_inverts_quasi31 k hCW)
  rw [h]
  exact nativeThetaHZero_inverts_perfect31 k hCW

def nativeThetaHZeroAfterPerf31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    SecondDerived31 R ⥤ ActualSYHZeroObj31 k R :=
  qPerfLift31 (nativeThetaHZeroAfterAc31 k hCW) (nativeThetaHZeroAfterAc_inverts31 k hCW)

theorem nativeThetaHZero_afterPerf_map31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    {A B : BoundedCoh R} (f : A ⟶ B) :
    (nativeThetaHZeroAfterPerf31 k hCW).map ((qPerf31 R).map ((qAc R).map f)) =
      (nativeThetaHZeroFunctor31 k).map f :=
  (qPerf_lift_map31 (nativeThetaHZeroAfterAc31 k hCW) (nativeThetaHZeroAfterAc_inverts31 k hCW)
    ((qAc R).map f)).trans
    (qAc_lift_map (nativeThetaHZeroFunctor31 k) (nativeThetaHZero_inverts_quasi31 k hCW) f)

#print axioms nativeThetaHZero_inverts_perfect31
#print axioms nativeThetaHZero_inverts_quasi31
#print axioms nativeThetaHZeroAfterAc31
#print axioms nativeThetaHZeroAfterPerf31
#print axioms nativeThetaHZero_afterPerf_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
