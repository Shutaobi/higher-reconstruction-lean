import HigherReconstruction.PaperJoins.Sec085ConeTriangleSquareLiteralHomotopyMatrix
import HigherReconstruction.DiagonalBRTVNativeTestPeriodicTriangle21
import HigherReconstruction.DiagonalBRTVNativeTestProjectionNormalized31
import HigherReconstruction.HHPeriodMorphism

/- The original represented native triangles satisfy TR3 on the three
specified arrows. The filler is the image of a preimage of id_Z
in the actual cone under a concrete homotopy square, not an appeal
to exact Hom sequences or a triangulation axiom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalClasses
universe u v w
variable {k : Type u} [Field k]
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1800000

theorem actualRepresentedTestFill85 {O : Type w} {L : Table.{u,v,w} k O}
    {X Y Z X' Y' Z' : O} (t : L.Test X Y Z) (s : L.Test X' Y' Z')
    (ht : t.represents) (hs : s.represents) (a : L.Hom X X' 0) (b : L.Hom Y Y' 0)
    (square : L.comp (zero_add (0:ℤ)) b (Table.degreeZero t.f) =
      L.comp (zero_add (0:ℤ)) (Table.degreeZero s.f) a) :
    ∃ q : L.Hom Z Z' 0, L.comp (zero_add (0:ℤ)) q (Table.degreeZero t.i) =
      L.comp (zero_add (0:ℤ)) (Table.degreeZero s.i) b ∧
      L.comp (zero_add (0+1:ℤ)) a (actualNativeTestConnectingClass31 t ht) =
        L.comp (add_zero (0+1:ℤ)) (actualNativeTestConnectingClass31 s hs) q := by
  obtain ⟨a,rfl⟩ := (exacts (L.hom X X') 0).mkQ_surjective a
  obtain ⟨b,rfl⟩ := (exacts (L.hom Y Y') 0).mkQ_surjective b
  have he := (L.comp_cls (zero_add (0:ℤ)) b t.f).symm.trans
    (square.trans (L.comp_cls (zero_add (0:ℤ)) s.f a))
  have he' := (cls_eq (L.zcomp (zero_add (0:ℤ)) b t.f) (L.zcomp (zero_add (0:ℤ)) s.f a)).mp he
  obtain ⟨w,hw⟩ := (DiagonalEnriched.boundary_at (D:=L.hom X Y') (n:=(-1:ℤ))
    (L.m (zero_add (0:ℤ)) b.val t.f.val - L.m (zero_add (0:ℤ)) s.f.val a.val)).mp he'
  let P := actualRepresentedConeSquareMatrix85 t.f s.f a b w hw
  obtain ⟨x,hx⟩ := (onH_bij (t.check Z) (ht Z) 0).surjective (L.ident Z)
  let q := onH (s.check Z) 0 (onH (P Z) 0 x)
  have hy : onH (Table.conePostRightClosedChain31 t.f t.i) 0 x =
      onH (actualNativeConeInclude31 (Table.post Y t.f)) 0 (L.ident Y) := by
    apply (onH_bij (t.check Y) (ht Y) 0).injective
    calc
      _ = L.comp (zero_add (0:ℤ)) (onH (t.check Z) 0 x) (Table.degreeZero t.i) :=
        t.onH_rightClosed31 t.i x
      _ = Table.degreeZero t.i := by rw [hx,(Table.unitH (Table.degreeZero t.i)).1]
      _ = onH (Table.post Y t.i) 0 (L.ident Y) :=
        ((Table.postH t.i (L.ident Y)).trans (Table.unitH (Table.degreeZero t.i)).2).symm
      _ = _ := (actualNativeTestConeInclude_checkH31 t Y 0 (L.ident Y)).symm
  refine ⟨q,?_,?_⟩
  · calc
      _ = onH (s.check Y) 0 (onH (Table.conePostRightClosedChain31 s.f t.i) 0 (onH (P Z) 0 x)) :=
        (s.onH_rightClosed31 t.i (onH (P Z) 0 x)).symm
      _ = onH (s.check Y) 0 (onH (P Y) 0 (onH (Table.conePostRightClosedChain31 t.f t.i) 0 x)) :=
        congrArg (onH (s.check Y) 0) (actualRepresentedConeSquareRight85 t.f s.f a b w hw t.i 0 x).symm
      _ = onH (s.check Y) 0 (onH (P Y) 0 (onH (actualNativeConeInclude31 (Table.post Y t.f)) 0 (L.ident Y))) :=
        congrArg (fun z => onH (s.check Y) 0 (onH (P Y) 0 z)) hy
      _ = onH (Table.post Y s.i) 0 (onH (Table.post Y b) 0 (L.ident Y)) :=
        (congrArg (onH (s.check Y) 0) (actualRepresentedConeSquareInclude85
          t.f s.f a b w hw Y 0 (L.ident Y))).trans
            (actualNativeTestConeInclude_checkH31 s Y 0 (onH (Table.post Y b) 0 (L.ident Y)))
      _ = _ := by rw [Table.postH,Table.postH,(Table.unitH (Table.degreeZero b)).2]
  · have ep : actualNativeConeProjectionH31 (Table.post Z t.f) 0 x =
        actualNativeTestConnectingClass31 t ht := by
      rw [actualNativeTestProjection_matchesCompNormalized31 t ht 0 x,hx,
        (Table.unitH (actualNativeTestConnectingClass31 t ht)).2]
    calc
      _ = onH (Table.post Z a) (0+1) (actualNativeTestConnectingClass31 t ht) :=
        (Table.postH a (actualNativeTestConnectingClass31 t ht)).symm
      _ = onH (Table.post Z a) (0+1) (actualNativeConeProjectionH31 (Table.post Z t.f) 0 x) :=
        congrArg (onH (Table.post Z a) (0+1)) ep.symm
      _ = actualNativeConeProjectionH31 (Table.post Z s.f) 0 (onH (P Z) 0 x) :=
        (actualRepresentedConeSquareProject85 t.f s.f a b w hw Z 0 x).symm
      _ = _ := actualNativeTestProjection_matchesCompNormalized31 s hs 0 (onH (P Z) 0 x)

variable {O : Type v} (T : Table.{u,u,v} k O)
local notation "C₁" => actualNativeTestPeriodicCat31 T
local notation "gr₁" => actualNativeTestPeriodicGrade31 T

private theorem representedGradeMul85 {A B C : O} {i j n : ℤ} (e : j+i=n)
    (x : T.Hom A B i) (y : T.Hom B C j) :
    (C₁).mul (gr₁ A B i x).val (gr₁ B C j y).val =
      (gr₁ A C n (T.comp e y x)).val := actualTableRawSumMul_at_to31 (actualTableHOnly31 T) e y x

theorem actualNativeTestPeriodicFill85 : (actualNativeTestPeriodicCat31 T).Fill := by
  intro X Y Z U V W f j d g l c i b h h' hi hb sq
  obtain ⟨t,ht,rfl,rfl,rfl⟩ := h.dist
  obtain ⟨s,hs,rfl,rfl,rfl⟩ := h'.dist
  obtain ⟨a,ha⟩ := (gr₁ X U 0).surjective ⟨i,hi⟩
  obtain ⟨a',ha'⟩ := (gr₁ Y V 0).surjective ⟨b,hb⟩
  have e₁ : (gr₁ X U 0 a).val = i := congrArg Subtype.val ha
  have e₂ : (gr₁ Y V 0 a').val = b := congrArg Subtype.val ha'
  subst i
  subst b
  have hsquare : T.comp (zero_add (0:ℤ)) a' (Table.degreeZero t.f) =
      T.comp (zero_add (0:ℤ)) (Table.degreeZero s.f) a := by
    apply (gr₁ X V 0).injective
    apply Subtype.ext
    exact (representedGradeMul85 T (zero_add (0:ℤ)) (Table.degreeZero t.f) a').symm.trans
      (sq.trans (representedGradeMul85 T (zero_add (0:ℤ)) a (Table.degreeZero s.f)))
  obtain ⟨q,hq,hd⟩ := actualRepresentedTestFill85 t s ht hs a a' hsquare
  refine ⟨(gr₁ Z W 0 q).val,(gr₁ Z W 0 q).property,?_,?_⟩
  · exact (representedGradeMul85 T (zero_add (0:ℤ)) (Table.degreeZero t.i) q).trans
      ((congrArg (fun x => (gr₁ Y W 0 x).val) hq).trans
        (representedGradeMul85 T (zero_add (0:ℤ)) a' (Table.degreeZero s.i)).symm)
  · exact (representedGradeMul85 T (zero_add (0+1:ℤ)) (actualNativeTestConnectingClass31 t ht) a).trans
      ((congrArg (fun x => (gr₁ Z U (0+1) x).val) hd).trans
        (representedGradeMul85 T (add_zero (0+1:ℤ)) q (actualNativeTestConnectingClass31 s hs)).symm)

#print axioms actualRepresentedTestFill85
#print axioms actualNativeTestPeriodicFill85
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end