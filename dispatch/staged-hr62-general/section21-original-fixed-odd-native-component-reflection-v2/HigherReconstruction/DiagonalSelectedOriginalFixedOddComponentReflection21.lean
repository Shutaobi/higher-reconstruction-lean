import HigherReconstruction.DiagonalSection31DROriginalHochFixedOddModels31
import HigherReconstruction.DiagonalSection31DROriginalFixedStrictPointCompare31

/-! Components of the literal original fixed-to-odd MC map. The input is
injectivity on components of this very simplicial map, not a chosen inverse,
not an arbitrary component theorem for other roofs. The original fixed-to-even
leg is still used only forwards. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open DR.Simplicial

private abbrev nativeMCArcSketch21 (X : SetData) : DR.Sketch :=
  ⟨X.obj 0,X.Arc⟩

def nativeMCComponentSetoid21 (X : SetData) : Setoid (X.obj 0) where
  r := (nativeMCArcSketch21 X).Linked
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro x
      exact .refl x
    · intro x y h
      exact .symm x y h
    · intro x y z a b
      exact .trans x y z a b

def nativeMCComponentsMap21 {X Y : SetData} (f : Map X Y) :
    Quotient (nativeMCComponentSetoid21 X) → Quotient (nativeMCComponentSetoid21 Y) :=
  Quotient.map (f.app 0) (by
    intro x y h
    exact DR.Sketch.carry (X:=nativeMCArcSketch21 X) (Y:=nativeMCArcSketch21 Y)
      (fun _ _ e => f.arc e) h)

private theorem nativeMCComponentEq_of_linked21 {S : DR.Sketch} {X : SetData}
    (A : Model S X) {u v : S.V} (h : S.Linked u v) :
    Quotient.mk (nativeMCComponentSetoid21 X) (A.pts u) =
      Quotient.mk (nativeMCComponentSetoid21 X) (A.pts v) := by
  have c : DR.Sketch.Covers (X:=S) (Y:=nativeMCArcSketch21 X) (fun x => A.pts x) := by
    intro x y e
    exact A.lines x y e
  exact Quotient.sound (DR.Sketch.carry c h)

private theorem nativeMCLinked_of_componentEq21 {S : DR.Sketch} {X : SetData}
    (A : Model S X) {u v : S.V}
    (h : Quotient.mk (nativeMCComponentSetoid21 X) (A.pts u) =
      Quotient.mk (nativeMCComponentSetoid21 X) (A.pts v)) : S.Linked u v := by
  have c : DR.Sketch.Covers (X:=nativeMCArcSketch21 X) (Y:=S) (fun x => A.pts.symm x) := by
    intro x y e
    have e' : X.Arc (A.pts (A.pts.symm x)) (A.pts (A.pts.symm y)) := by
      simpa only [Equiv.apply_symm_apply] using e
    exact (A.lines (A.pts.symm x) (A.pts.symm y)).symm e'
  have e : (nativeMCArcSketch21 X).Linked (A.pts u) (A.pts v) := Quotient.exact h
  simpa only [Equiv.symm_apply_apply] using DR.Sketch.carry c e

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]

/-- Reflection on the same original fixed vertices. The only named
hypothesis here is the necessary component injectivity on the literal map. -/
theorem originalFixedToOdd_joined_reflect_of_pi021 (P : Palette k I) (W : ℕ)
    (inj : Function.Injective (nativeMCComponentsMap21 (originalFixedToOddMCMap31 P W)))
    {f g : Arrays P} (hf : MC P .fixed (W:ℤ) f) (hg : MC P .fixed (W:ℤ) g)
    (path : Joined P .odd (W:ℤ) f g) : Joined P .fixed (W:ℤ) f g := by
  let A := originalFixedHochMCModel31 P W
  let B := originalOddHochMCModel31 P W
  let m := originalFixedToOddMCMap31 P W
  let s := DR.straight (inclusion_DR P (W:ℤ))
  let u : DR.Vert P .fixed (W:ℤ) := ⟨f,hf⟩
  let v : DR.Vert P .fixed (W:ℤ) := ⟨g,hg⟩
  have q : (DR.arrays P .odd (W:ℤ)).Linked (s u) (s v) :=
    (DR.arrays_iff (s u) (s v)).mp path
  have e := nativeMCComponentEq_of_linked21 B q
  have hu : m.app 0 (A.pts u) = B.pts (s u) := originalFixedToOddMCMap_point31 P W u
  have hv : m.app 0 (A.pts v) = B.pts (s v) := originalFixedToOddMCMap_point31 P W v
  have hit : nativeMCComponentsMap21 m (Quotient.mk _ (A.pts u)) =
      nativeMCComponentsMap21 m (Quotient.mk _ (A.pts v)) := by
    change Quotient.mk (nativeMCComponentSetoid21 (originalHochSideMC31 P .odd W))
        (m.app 0 (A.pts u)) =
      Quotient.mk (nativeMCComponentSetoid21 (originalHochSideMC31 P .odd W))
        (m.app 0 (A.pts v))
    rw [hu,hv]
    exact e
  exact (DR.arrays_iff u v).mpr (nativeMCLinked_of_componentEq21 A (inj hit))

/-- The conclusion of the original through_fixed at its actual width.
There is no inverse or component-compatibility hypothesis on restrict. -/
theorem original_through_fixed_of_pi021 (P : Palette k I) (W : ℕ)
    (inj : Function.Injective (nativeMCComponentsMap21 (originalFixedToOddMCMap31 P W)))
    {f g : Arrays P} (hf : MC P .fixed (W:ℤ) f) (hg : MC P .fixed (W:ℤ) g)
    (path : Joined P .odd (W:ℤ) f g) :
    Joined P .even (W:ℤ) (restrict P f) (restrict P g) :=
  map_joined P (literal_DR P (W:ℤ))
    (originalFixedToOdd_joined_reflect_of_pi021 P W inj hf hg path)

#print axioms nativeMCComponentsMap21
#print axioms originalFixedToOdd_joined_reflect_of_pi021
#print axioms original_through_fixed_of_pi021
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
