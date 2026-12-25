import HigherReconstruction.DiagonalBRTVNativeConeTestRightNaturality31
import HigherReconstruction.DiagonalBRTVNativeTestConeIncludeNaturality31
import HigherReconstruction.DiagonalBRTVNativeConeProjectionH31

/- A homotopy-commuting square of zero cycles induces the honest
two-by-two chain map on the two represented cones. Its second
coordinate is literal, with the original shift sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalClasses
universe u v w
variable {k : Type u} [Field k] {O : Type w} {L : Table.{u,v,w} k O}
variable {X Y X' Y' : O} (f : L.ZMap X Y 0) (g : L.ZMap X' Y' 0)
    (a : L.ZMap X X' 0) (b : L.ZMap Y Y' 0) (h : (L.hom X Y').X (-1))
    (dh : (L.hom X Y').d (-1) h =
      L.m (zero_add (0:ℤ)) b.val f.val - L.m (zero_add (0:ℤ)) g.val a.val)
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

include dh in
private theorem actualSquareHomotopyD85 (W : O) (n : ℤ) (x : (L.hom W X).X (n+1)) :
    (L.hom W Y').d n (L.m (show (-1:ℤ)+(n+1)=n by omega) h x) =
      (L.m (zero_add (n+1)) b.val (L.m (zero_add (n+1)) f.val x) -
       L.m (zero_add (n+1)) g.val (L.m (zero_add (n+1)) a.val x)) -
        L.m (show (-1:ℤ)+(n+1+1)=n+1 by omega) h ((L.hom W X).d (n+1) x) := by
  rw [L.leibniz,dh,map_sub,LinearMap.sub_apply]
  calc
    _ = (L.m (zero_add (n+1)) b.val (L.m (zero_add (n+1)) f.val x) -
         L.m (zero_add (n+1)) g.val (L.m (zero_add (n+1)) a.val x)) +
          -(L.m (show (-1:ℤ)+(n+1+1)=n+1 by omega) h ((L.hom W X).d (n+1) x)) :=
      congrArg₂ HAdd.hAdd (congrArg₂ HSub.hSub
        (L.reassoc (zero_add (0:ℤ)) (zero_add (n+1)) (zero_add (n+1)) (zero_add (n+1)) b.val f.val x)
        (L.reassoc (zero_add (0:ℤ)) (zero_add (n+1)) (zero_add (n+1)) (zero_add (n+1)) g.val a.val x)) rfl
    _ = _ := (sub_eq_add_neg _ _).symm

include a b h in
private def actualNativeSquareFn85 (W : O) (n : ℤ) :
    ((L.hom W Y).X n × (L.hom W X).X (n+1)) →ₗ[k]
      ((L.hom W Y').X n × (L.hom W X').X (n+1)) :=
  (((L.m (zero_add n) b.val).comp (LinearMap.fst k _ _) +
    (L.m (show (-1:ℤ)+(n+1)=n by omega) h).comp (LinearMap.snd k _ _))).prod
      ((L.m (zero_add (n+1)) a.val).comp (LinearMap.snd k _ _))

include dh in
def actualRepresentedConeSquareMatrix85 (W : O) :
    Chain (mappingCone (Table.post W f)) (mappingCone (Table.post W g)) where
  app n := actualNativeSquareFn85 a b h W n
  comm n x := by
    apply Prod.ext
    · have hb := (Table.post W b).comm n x.1
      change (L.hom W Y').d n (L.m (zero_add n) b.val x.1) =
        L.m (zero_add (n+1)) b.val ((L.hom W Y).d n x.1) at hb
      change (L.hom W Y').d n (L.m (zero_add n) b.val x.1 +
          L.m (show (-1:ℤ)+(n+1)=n by omega) h x.2) +
        L.m (zero_add (n+1)) g.val (L.m (zero_add (n+1)) a.val x.2) =
        L.m (zero_add (n+1)) b.val ((L.hom W Y).d n x.1 + L.m (zero_add (n+1)) f.val x.2) +
          L.m (show (-1:ℤ)+(n+1+1)=n+1 by omega) h (-(L.hom W X).d (n+1) x.2)
      rw [map_add,hb,actualSquareHomotopyD85 f g a b h dh W n x.2,map_add,map_neg]
      abel
    · change -(L.hom W X').d (n+1) ((Table.post W a).app (n+1) x.2) =
        (Table.post W a).app (n+1+1) (-(L.hom W X).d (n+1) x.2)
      rw [(Table.post W a).comm,map_neg]

/-- The cone matrix commutes with precomposition by every original
closed degree-zero arrow. This is used at the actual second edge
of the represented source triangle, not just at an object. -/
theorem actualRepresentedConeSquareRight85 {U V : O} (j : L.ZMap U V 0)
    (n : ℤ) (x : H (mappingCone (Table.post V f)) n) :
    onH (actualRepresentedConeSquareMatrix85 f g a b h dh U) n
        (onH (Table.conePostRightClosedChain31 f j) n x) =
      onH (Table.conePostRightClosedChain31 g j) n
        (onH (actualRepresentedConeSquareMatrix85 f g a b h dh V) n x) := by
  obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective x
  change onH (actualRepresentedConeSquareMatrix85 f g a b h dh U) n
    (onH (Table.conePostRightClosedChain31 f j) n (cls (mappingCone (Table.post V f)) n z)) =
    onH (Table.conePostRightClosedChain31 g j) n
      (onH (actualRepresentedConeSquareMatrix85 f g a b h dh V) n (cls (mappingCone (Table.post V f)) n z))
  simp only [onH_cls]
  apply congrArg (cls (mappingCone (Table.post U g)) n)
  apply Subtype.ext
  apply Prod.ext
  · let e : (-1:ℤ)+(n+1)=n := by omega
    change L.m (zero_add n) b.val (L.m (add_zero n) z.val.1 j.val) +
        L.m e h (L.m (add_zero (n+1)) z.val.2 j.val) =
      L.m (add_zero n) (L.m (zero_add n) b.val z.val.1 + L.m e h z.val.2) j.val
    rw [← L.reassoc (zero_add n) (add_zero n) (add_zero n) (zero_add n) b.val z.val.1 j.val,
      ← L.reassoc e (add_zero n) (add_zero (n+1)) e h z.val.2 j.val,map_add,LinearMap.add_apply]
  · exact (L.reassoc (zero_add (n+1)) (add_zero (n+1)) (add_zero (n+1))
      (zero_add (n+1)) a.val z.val.2 j.val).symm

theorem actualRepresentedConeSquareInclude85 (W : O) (n : ℤ) (x : L.Hom W Y n) :
    onH (actualRepresentedConeSquareMatrix85 f g a b h dh W) n
        (onH (actualNativeConeInclude31 (Table.post W f)) n x) =
      onH (actualNativeConeInclude31 (Table.post W g)) n (onH (Table.post W b) n x) := by
  obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective x
  change onH (actualRepresentedConeSquareMatrix85 f g a b h dh W) n
      (onH (actualNativeConeInclude31 (Table.post W f)) n (cls (L.hom W Y) n z)) =
    onH (actualNativeConeInclude31 (Table.post W g)) n (onH (Table.post W b) n (cls (L.hom W Y) n z))
  simp only [onH_cls]
  apply congrArg (cls (mappingCone (Table.post W g)) n)
  apply Subtype.ext
  change (L.m (zero_add n) b.val z.val + L.m (show (-1:ℤ)+(n+1)=n by omega) h 0,
      L.m (zero_add (n+1)) a.val 0) = (L.m (zero_add n) b.val z.val,0)
  rw [map_zero,add_zero,map_zero]

theorem actualRepresentedConeSquareProject85 (W : O) (n : ℤ)
    (x : H (mappingCone (Table.post W f)) n) :
    actualNativeConeProjectionH31 (Table.post W g) n
        (onH (actualRepresentedConeSquareMatrix85 f g a b h dh W) n x) =
      onH (Table.post W a) (n+1) (actualNativeConeProjectionH31 (Table.post W f) n x) := by
  obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective x
  change actualNativeConeProjectionH31 (Table.post W g) n
      (onH (actualRepresentedConeSquareMatrix85 f g a b h dh W) n (cls (mappingCone (Table.post W f)) n z)) =
    onH (Table.post W a) (n+1) (actualNativeConeProjectionH31 (Table.post W f) n (cls (mappingCone (Table.post W f)) n z))
  rw [onH_cls,actualNativeConeProjectionH_cls31,actualNativeConeProjectionH_cls31,onH_cls]
  exact congrArg (cls (L.hom W X') (n+1)) (Subtype.ext rfl)

#print axioms actualRepresentedConeSquareMatrix85
#print axioms actualRepresentedConeSquareRight85
#print axioms actualRepresentedConeSquareInclude85
#print axioms actualRepresentedConeSquareProject85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end