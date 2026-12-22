import HigherReconstruction.DiagonalBRTVAdmitHull
import HigherReconstruction.DiagonalBRTVReplete
import HigherReconstruction.DiagonalBRTVNativeConeTestUniqueClass31

/-! An intrinsic finite Hull witness inside a full residue hull
can be read in the ambient model. In the cone step we take an actual
ambient Test of exactly the same closed first arrow, restrict it,
and use the representing-object match. No assertion that all tests
are automatically preserved by a full inclusion is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Hull
universe u v w
variable {k : Type u} [Field k] {X : Type w} {L : Table.{u,v,w} k X}

private abbrev hullFull21 (L : Table.{u,v,w} k X) (K : X) :=
  L.full (fun x : Subtype (L.Hull K) => x.val)

theorem ambient_of_internal_sameCone21 (cL : L.Cones) {K : X}
    {A B : Subtype (L.Hull K)}
    (h : (hullFull21 L K).Hull A B) : L.Hull A.val B.val := by
  induction h with
  | base => exact .base
  | @summand U V n e _ ih =>
    exact .summand (n:=n) (show L.GrSplit U.val V.val n from e) ih
  | @cone U V W e _ _ ih jh =>
    obtain ⟨c,hc⟩ := e
    let f : L.ZMap U.val V.val 0 := c.f
    obtain ⟨Z,d,ed,hd⟩ := cL U.val V.val f
    let tagged : Subtype (L.Hull K) :=
      ⟨Z,.cone ⟨d,hd⟩ U.property V.property⟩
    let d' : (hullFull21 L K).Test U V tagged := ⟨d.f,d.i,d.h,d.dh⟩
    have hd' : d'.represents := fun t => hd t.val
    have eclosed : c.f = d'.f := ed.symm
    obtain ⟨m⟩ := d'.match_of_sameClosed31 c eclosed hd' hc
    obtain ⟨m'⟩ := Table.ofFull m
    exact Table.Hull.replete m' (.cone ⟨d,hd⟩ ih jh)

#print axioms ambient_of_internal_sameCone21
end HigherReconstruction.PointRecovery.Morita.Table.Hull
end
