import HigherReconstruction.DiagonalBRTVNativeDerivedConeCommonSquare31
import HigherReconstruction.DiagonalBRTVNativeDerivedConeHomotopySquare31
import HigherReconstruction.DiagonalBRTVNativeKbTrueLeftCalculus31

/-! The actual qAc mapping-cone object is independent up to isomorphism
of the chosen native arrow representative. Two columns of native
quasi-isomorphisms and genuine homotopies provide the comparison.
Thus the native qPerf denominators are exactly maps whose actual
derived cone is perfect. This is an identification of morphism
properties, not an unprovided second Θ equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open NativeHomotopy (NativeHomotopic native_symm native_comp_right qAc_map_eq_iff_postHomotopy31)
universe u
variable {R : Type u} [CommRing R]

theorem nativeDerivedCone_iso_of_arrowIso31 {A B C D : BoundedCoh R} {f : A ⟶ B} {g : C ⟶ D}
    (e : Arrow.mk ((qAc R).map f) ≅ Arrow.mk ((qAc R).map g)) :
    Nonempty ((qAc R).obj (chainCone31 f) ≅ (qAc R).obj (chainCone31 g)) := by
  obtain ⟨r⟩ := nativeCommonDerivedConeSquare_exists31 e
  obtain ⟨Y₁,s,hs,hsq⟩ := (qAc_map_eq_iff_postHomotopy31 R (r.frontIn ≫ r.arrow)
    (f ≫ r.frontOut)).mp r.frontSquare
  have hq₂ : (qAc R).map ((r.backIn ≫ r.arrow) ≫ s) = (qAc R).map ((g ≫ r.backOut) ≫ s) := by
    calc
      (qAc R).map ((r.backIn ≫ r.arrow) ≫ s) =
          (qAc R).map (r.backIn ≫ r.arrow) ≫ (qAc R).map s :=
        (qAc R).map_comp (r.backIn ≫ r.arrow) s
      _ = (qAc R).map (g ≫ r.backOut) ≫ (qAc R).map s :=
        congrArg (fun h : (qAc R).obj C ⟶ (qAc R).obj r.Y => h ≫ (qAc R).map s) r.backSquare
      _ = (qAc R).map ((g ≫ r.backOut) ≫ s) := ((qAc R).map_comp (g ≫ r.backOut) s).symm
  obtain ⟨Y₂,t,ht,htq⟩ := (qAc_map_eq_iff_postHomotopy31 R ((r.backIn ≫ r.arrow) ≫ s)
    ((g ≫ r.backOut) ≫ s)).mp hq₂
  let j : r.X ⟶ Y₂ := r.arrow ≫ s ≫ t
  let a : B ⟶ Y₂ := r.frontOut ≫ s ≫ t
  let b : D ⟶ Y₂ := r.backOut ≫ s ≫ t
  have hs₁ : NativeHomotopic (A:=A) (B:=Y₂) (((r.frontIn ≫ r.arrow) ≫ s) ≫ t)
      (((f ≫ r.frontOut) ≫ s) ≫ t) :=
    native_comp_right (A:=A) (B:=Y₁) (C:=Y₂) t hsq
  have hfront : NativeHomotopic (A:=A) (B:=Y₂) (f ≫ a) (r.frontIn ≫ j) := by
    apply native_symm
    simpa only [a,j,Category.assoc] using hs₁
  have hback : NativeHomotopic (A:=C) (B:=Y₂) (g ≫ b) (r.backIn ≫ j) := by
    apply native_symm
    simpa only [b,j,Category.assoc] using htq
  have hpost := nativeQuasi_comp31 s t hs ht
  have ha : (quasiIso R) a := nativeQuasi_comp31 r.frontOut (s ≫ t) r.frontOut_quasi hpost
  have hb : (quasiIso R) b := nativeQuasi_comp31 r.backOut (s ≫ t) r.backOut_quasi hpost
  obtain ⟨e₁⟩ := nativeChainCone_iso_of_homotopySquare31 f j r.frontIn a hfront r.frontIn_quasi ha
  obtain ⟨e₂⟩ := nativeChainCone_iso_of_homotopySquare31 g j r.backIn b hback r.backIn_quasi hb
  exact ⟨e₁ ≪≫ e₂.symm⟩

/-- A representative of the actual derived arrow, not just two isomorphic objects. -/
structure NativeDerivedArrowRep31 {X Y : FirstDerived R} (f : X ⟶ Y) where
  A : BoundedCoh R
  B : BoundedCoh R
  native : A ⟶ B
  display : Arrow.mk ((qAc R).map native) ≅ Arrow.mk f

def nativeDerivedArrowRep31 {X Y : FirstDerived R} (f : X ⟶ Y) : NativeDerivedArrowRep31 f :=
  Classical.choice (by
    obtain ⟨A,B,g,⟨e⟩⟩ := derived_arrow_iso_native31 f
    exact ⟨⟨A,B,g,e⟩⟩)

def nativeDerivedCone31 {X Y : FirstDerived R} (f : X ⟶ Y) : FirstDerived R :=
  (qAc R).obj (chainCone31 (nativeDerivedArrowRep31 f).native)

theorem nativeDerivedCone_iso_native31 {A B : BoundedCoh R} (f : A ⟶ B) :
    Nonempty ((qAc R).obj (chainCone31 f) ≅ nativeDerivedCone31 ((qAc R).map f)) :=
  nativeDerivedCone_iso_of_arrowIso31 (nativeDerivedArrowRep31 ((qAc R).map f)).display.symm

theorem nativeDerivedCone_iso31 {A B C D : FirstDerived R} {f : A ⟶ B} {g : C ⟶ D}
    (e : Arrow.mk f ≅ Arrow.mk g) : Nonempty (nativeDerivedCone31 f ≅ nativeDerivedCone31 g) :=
  nativeDerivedCone_iso_of_arrowIso31
    ((nativeDerivedArrowRep31 f).display ≪≫ e ≪≫ (nativeDerivedArrowRep31 g).display.symm)

/-- The Verdier predicate expressed by the actual derived cone object. -/
def nativeDerivedPerfectConeDenom31 (R : Type u) [CommRing R] : MorphismProperty (FirstDerived R) :=
  fun _ _ f => FirstDerivedPerfect31 (nativeDerivedCone31 f)

theorem nativeDerivedPerfectConeDenom_agrees31 (R : Type u) [CommRing R] :
    nativeDerivedPerfectConeDenom31 R = perfectConeDerived31 R := by
  apply MorphismProperty.ext
  intro X Y f
  constructor
  · intro h
    let g := nativeDerivedArrowRep31 f
    exact ⟨g.A,g.B,g.native,h,⟨g.display⟩⟩
  · rintro ⟨A,B,g,hg,⟨e⟩⟩
    let r := nativeDerivedArrowRep31 f
    obtain ⟨i⟩ := nativeDerivedCone_iso_of_arrowIso31 (e ≪≫ r.display.symm)
    exact (firstDerivedPerfect31_iff_of_iso i).mp hg

theorem nativeDerivedPerfectConeDenom_on_native31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (nativeDerivedPerfectConeDenom31 R) ((qAc R).map f) ↔ (perfectCone31 R) f := by
  obtain ⟨e⟩ := nativeDerivedCone_iso_native31 f
  exact (firstDerivedPerfect31_iff_of_iso e).symm

theorem nativeDerivedPerfectConeDenom_localizes31 (R : Type u) [CommRing R] :
    (qPerf31 R).IsLocalization (nativeDerivedPerfectConeDenom31 R) := by
  rw [nativeDerivedPerfectConeDenom_agrees31]
  infer_instance

#print axioms nativeDerivedCone_iso_of_arrowIso31
#print axioms nativeDerivedCone_iso_native31
#print axioms nativeDerivedPerfectConeDenom_agrees31
#print axioms nativeDerivedPerfectConeDenom_localizes31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
