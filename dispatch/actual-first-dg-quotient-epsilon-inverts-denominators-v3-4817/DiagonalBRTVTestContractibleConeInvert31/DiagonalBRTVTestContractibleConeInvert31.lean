import HigherReconstruction.DiagonalAcyclic
import HigherReconstruction.DiagonalBRTVTest
import HigherReconstruction.DiagonalEnhancementHom
import HigherReconstruction.DiagonalBRTVIdentity

/-! A contraction of the actual represented cone makes the
Yoneda postcomposition by the specified original arrow quasi.
This does not rely on a named localization statement. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cls exacts onH onH_bij onH_cls)
open DiagonalTower (Quasi)
open DiagonalEnriched (Acyclic quasi_of_acyclic)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S}

theorem hom_acyclic_of_contraction31 (e : (L.hom Z Z).X (-1))
    (h : (L.hom Z Z).d (-1) e = L.id Z) (W : S) : Acyclic (L.hom W Z) := by
  intro n y hy
  refine ⟨L.m (show (-1:ℤ)+(n+1)=n by omega) e y,?_⟩
  have hzero : DiagonalWeights.twist (-1) (0 : (L.hom W Z).X (n+1)) = 0 := by
    simp [DiagonalWeights.twist]
  rw [L.leibniz,h,hy,map_zero,hzero,add_zero]
  exact (L.unit y).1

theorem Test.postQuasi_of_contraction31 (c : L.Test X Y Z) (hc : c.represents)
    (e : (L.hom Z Z).X (-1)) (h : (L.hom Z Z).d (-1) e = L.id Z) (W : S) :
    Quasi (L.post W c.f) :=
  quasi_of_acyclic _ ((hom_acyclic_of_contraction31 e h W).pull (c.check W) (hc W))

theorem postHZero_comp31 (f : L.ZMap X Y 0) (W : S) (x : L.Hom W X 0) :
    onH (L.post W f) 0 x = L.comp (zero_add (0:ℤ)) (degreeZero f) x := by
  obtain ⟨x,rfl⟩ := (exacts (L.hom W X) 0).mkQ_surjective x
  change onH (L.post W f) 0 (cls (L.hom W X) 0 x) =
    L.comp (zero_add (0:ℤ)) (cls (L.hom X Y) 0 f) (cls (L.hom W X) 0 x)
  calc
    _ = cls (L.hom W Y) 0 (DiagonalClasses.onCycles (L.post W f) 0 x) := onH_cls (L.post W f) x
    _ = cls (L.hom W Y) 0 (L.zcomp (zero_add (0:ℤ)) f x) :=
      congrArg (cls (L.hom W Y) 0) (Subtype.ext rfl)
    _ = _ := (L.comp_cls (zero_add (0:ℤ)) f x).symm

theorem Test.invertible_of_contraction31 (c : L.Test X Y Z) (hc : c.represents)
    (e : (L.hom Z Z).X (-1)) (h : (L.hom Z Z).d (-1) e = L.id Z) :
    L.Invertible (degreeZero c.f) := by
  let p := degreeZero c.f
  let q := zero_add (0:ℤ)
  obtain ⟨g,hg⟩ := (onH_bij _ (c.postQuasi_of_contraction31 hc e h Y) 0).surjective (L.ident Y)
  have hfg : L.comp q p g = L.ident Y := (postHZero_comp31 c.f Y g).symm.trans hg
  refine ⟨g,?_,hfg⟩
  apply (onH_bij _ (c.postQuasi_of_contraction31 hc e h X) 0).injective
  calc
    onH (L.post X c.f) 0 (L.comp q g p) = L.comp q p (L.comp q g p) :=
      postHZero_comp31 c.f X _
    _ = L.comp q (L.comp q p g) p := (L.reassocH q q q q p g p).symm
    _ = p := by rw [hfg]; exact (unitH p).1
    _ = L.comp q p (L.ident X) := (unitH p).2.symm
    _ = onH (L.post X c.f) 0 (L.ident X) := (postHZero_comp31 c.f X _).symm

#print axioms hom_acyclic_of_contraction31
#print axioms Test.postQuasi_of_contraction31
#print axioms postHZero_comp31
#print axioms Test.invertible_of_contraction31
end HigherReconstruction.PointRecovery.Morita.Table
end
