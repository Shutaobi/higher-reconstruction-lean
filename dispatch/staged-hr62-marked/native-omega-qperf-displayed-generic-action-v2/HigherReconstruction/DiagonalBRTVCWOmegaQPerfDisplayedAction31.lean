import HigherReconstruction.DiagonalBRTVCWSelectedQPerfSYDisplayed31

/-! Display the actual fixed-target full SY cohomology action for
every arrow of the same two-stage R-native localization. The only
object transports are the verified strict lift isomorphism. This
does not identify an arbitrary original S projection or assert a
bijective comparison with the full SY H⁰ category. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
open CategoryTheory BoundedCoh
open DiagonalClasses (H onH)
open BoundedSingularHom (cochain CW73FirstDerivedHomInvariant31)
open SelectedSYNativeInverse31 (nativeSYFixedHomH_afterPerf_facIso31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

abbrev nativeSYQObj31 (X : BoundedCoh R) : SecondDerived31 R :=
  (qPerf31 R).obj ((qAc R).obj X)

def nativeSYQPrecoh31 (T : BoundedCoh R) (q : ℤ) (hCW : CW73FirstDerivedHomInvariant31 k R)
    {A B : BoundedCoh R} (f : nativeSYQObj31 A ⟶ nativeSYQObj31 B) :
    ModuleCat.of k (H (cochain k B T) (q+1)) ⟶ ModuleCat.of k (H (cochain k A T) (q+1)) :=
  let G := nativeSYFixedHomH_afterPerf31 k T q hCW
  let η := nativeSYFixedHomH_afterPerf_facIso31 k T q hCW
  ((η.app A).inv ≫ G.map f ≫ (η.app B).hom).unop

private theorem native_display_id_core31 {D : Type*} [Category D] {X X' : D} (e : X ≅ X') :
    e.inv ≫ 𝟙 X ≫ e.hom = 𝟙 X' := by
  rw [Category.id_comp,e.inv_hom_id]

private theorem native_display_comp_core31 {D : Type*} [Category D]
    {X Y Z X' Y' Z' : D} (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    a.inv ≫ (f ≫ g) ≫ c.hom = (a.inv ≫ f ≫ b.hom) ≫ (b.inv ≫ g ≫ c.hom) := by
  simp only [Category.assoc,Iso.hom_inv_id_assoc]

private theorem native_display_map_core31 {X Q D : Type*}
    [Category X] [Category Q] [Category D] (L : X ⥤ Q) (G : Q ⥤ D) (F : X ⥤ D)
    (η : L ⋙ G ≅ F) {A B : X} (f : A ⟶ B) :
    (η.app A).inv ≫ G.map (L.map f) ≫ (η.app B).hom = F.map f :=
  NatIso.naturality_1 η f

variable (T : BoundedCoh R) (q : ℤ) (hCW : CW73FirstDerivedHomInvariant31 k R)
variable {A B C : BoundedCoh R}

theorem nativeSYQPrecoh_id31 :
    nativeSYQPrecoh31 k T q hCW (A:=A) (B:=A) (𝟙 (nativeSYQObj31 A)) =
      𝟙 (ModuleCat.of k (H (cochain k A T) (q+1))) := by
  let G := nativeSYFixedHomH_afterPerf31 k T q hCW
  let F := nativeSYFixedHomH31 k T (q+1)
  let η := nativeSYFixedHomH_afterPerf_facIso31 k T q hCW
  change ((η.app A).inv ≫ G.map (𝟙 (nativeSYQObj31 A)) ≫ (η.app A).hom).unop = _
  rw [CategoryTheory.Functor.map_id G (nativeSYQObj31 A)]
  exact congrArg (fun z : F.obj A ⟶ F.obj A => z.unop) (native_display_id_core31 (η.app A))

theorem nativeSYQPrecoh_comp31 (f : nativeSYQObj31 A ⟶ nativeSYQObj31 B)
    (g : nativeSYQObj31 B ⟶ nativeSYQObj31 C) :
    nativeSYQPrecoh31 k T q hCW (A:=A) (B:=C) (f ≫ g) =
      nativeSYQPrecoh31 k T q hCW (A:=B) (B:=C) g ≫ nativeSYQPrecoh31 k T q hCW (A:=A) (B:=B) f := by
  let G := nativeSYFixedHomH_afterPerf31 k T q hCW
  let F := nativeSYFixedHomH31 k T (q+1)
  let η := nativeSYFixedHomH_afterPerf_facIso31 k T q hCW
  change ((η.app A).inv ≫ G.map (f ≫ g) ≫ (η.app C).hom).unop = _
  rw [Functor.map_comp]
  exact congrArg (fun z : F.obj A ⟶ F.obj C => z.unop)
    (native_display_comp_core31 (η.app A) (η.app B) (η.app C) (G.map f) (G.map g))

theorem nativeSYQPrecoh_map31 (f : A ⟶ B) :
    nativeSYQPrecoh31 k T q hCW (A:=A) (B:=B) ((qPerf31 R).map ((qAc R).map f)) =
      ModuleCat.ofHom (onH (preFullChain k (A:=A) (B:=B) (C:=T) f) (q+1)) := by
  let L : BoundedCoh R ⥤ SecondDerived31 R := qAc R ⋙ qPerf31 R
  let G : SecondDerived31 R ⥤ (ModuleCat.{u} k)ᵒᵖ := nativeSYFixedHomH_afterPerf31 k T q hCW
  let F : BoundedCoh R ⥤ (ModuleCat.{u} k)ᵒᵖ := nativeSYFixedHomH31 k T (q+1)
  let η : L ⋙ G ≅ F := nativeSYFixedHomH_afterPerf_facIso31 k T q hCW
  have h := native_display_map_core31 L G F η f
  have hf : F.map f = (ModuleCat.ofHom (onH (preFullChain k (A:=A) (B:=B) (C:=T) f) (q+1))).op :=
    nativeSYFixedHomH31_map k T (q+1) f
  exact congrArg (fun z : F.obj A ⟶ F.obj B => z.unop) (h.trans hf)

#print axioms nativeSYQPrecoh31
#print axioms nativeSYQPrecoh_id31
#print axioms nativeSYQPrecoh_comp31
#print axioms nativeSYQPrecoh_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularPre
end
