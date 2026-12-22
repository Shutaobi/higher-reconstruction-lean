import HigherReconstruction.HRFormsKanClasses
import HigherReconstruction.HRFormsVertexExtension

/- HRFormsKanConstant | interface from 4880e47f1e6c9bda4094d6c6675eb54ecfdf9565453b3f0af07423c7f2a8c0b3
Prove every horn of a constant simplicial set has a filler: connect each vertex to the horn center by an actual segment contained in the horn. No Kan or weak-equivalence inputs. -/

/-! A sharper test for the manuscript, independent of the optional general
Whitehead reconstruction of an inverse.  Constant targets are Kan; this
proof uses actual Δ-operators, not a horn-filling axiom. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial.Whitehead
variable {C : Type} {n : ℕ}
set_option maxHeartbeats 350000

open HigherReconstruction.HRForms

def constant (C : Type) : SetData where
  obj _ := C
  pull _ x := x
  id _ := rfl
  comp _ _ _ := rfl

def pt (a : Fin (n+1)) : Delta 0 n := HornCore.pt a

def segment (a b : Fin (n+1)) (h : a ≤ b) : Delta 1 n := HornCore.segment a b h

theorem leftEnd (a b : Fin (n+1)) (h : a ≤ b) :
    (segment a b h).comp (vertex 0) = pt a := rfl

theorem rightEnd (a b : Fin (n+1)) (h : a ≤ b) :
    (segment a b h).comp (vertex 1) = pt b := rfl

theorem center (i : Fin (n+2)) : inside i (pt i) := HornCore.center i

theorem in_segment {a b j i : Fin (n+2)} (h : a ≤ b) (hji : j ≠ i)
    (ha : a ≠ j) (hb : b ≠ j) : inside i (segment a b h) :=
  HornCore.in_segment h hji ha hb

def sectionAt {i : Fin (n+2)} (r : Horn (constant C) n i) : HornCore.Family C i :=
  fun m t h => r.app m t h

theorem sectionAt_law {i : Fin (n+2)} (r : Horn (constant C) n i) :
    HornCore.VertexLaw (sectionAt r) := by
  intro m t ht a
  exact r.natural t ht (pt a)

theorem on_segment {i a b : Fin (n+2)} (r : Horn (constant C) n i)
    (h : a ≤ b) (ht : inside i (segment a b h))
    (ha : inside i (pt a)) (hb : inside i (pt b)) :
    r.app 0 (pt a) ha = r.app 0 (pt b) hb :=
  HornCore.on_segment (sectionAt r) (sectionAt_law r) h ht ha hb

theorem to_center {i a : Fin (n+2)} (r : Horn (constant C) n i)
    (ha : inside i (pt a)) :
    r.app 0 (pt i) (center i) = r.app 0 (pt a) ha :=
  HornCore.to_center (sectionAt r) (sectionAt_law r) ha

theorem constant_kan (C : Type) : Kan (constant C) := by
  intro n i r
  exact HornCore.fill (sectionAt r) (sectionAt_law r)

#print axioms sectionAt_law
#print axioms segment
#print axioms in_segment
#print axioms on_segment
#print axioms constant_kan
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial.Whitehead
end

/- HRFormsKanLinks | interface from 440924b474062bf11592735e5022800f8754159646da0de9d3a8139c382eba48
For a simplicial map with the actual endpoint models, prove preservation and reflection of Linked by applying weak-equivalence surjectivity to the single Kan target constant(π₀ source). No inverse, paths, Whitehead or Kan assertion for either MC space is imported. Weak itself is not proven here. -/

/-! The only simplicial conclusion needed in §3.1 is preservation and
reflection of linked vertices.  Use weak equivalence on the single Kan
target constant(π₀ X).  Only surjectivity there is needed.  This avoids
any separate Kan theorem for the MC spaces and any Whitehead input. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial.Whitehead
variable {C : Type} {n : ℕ} {S T : Sketch} {X Y : SetData}
set_option maxHeartbeats 370000

def componentRel (S : Sketch) : Setoid S.V where
  r := S.Linked
  iseqv := ⟨fun x => .refl x,fun h => .symm _ _ h,fun h k => .trans _ _ _ h k⟩

abbrev Components (S : Sketch) := Quotient (componentRel S)
def component (x : S.V) : Components S := Quotient.mk (componentRel S) x

theorem sameComponent (x y : S.V) : component (S:=S) x = component (S:=S) y ↔ S.Linked x y :=
  by
    refine ⟨Quotient.exact, ?_⟩
    intro h
    exact @Quotient.sound _ (componentRel S) x y h

variable (a : Model S X)
theorem arc_components {x y : X.obj 0} (r : X.Arc x y) :
    component (S:=S) (a.pts.symm x) = component (S:=S) (a.pts.symm y) := by
  apply (sameComponent (S:=S) _ _).mpr
  refine .rel _ _ ⟨(a.lines _ _).symm ?_⟩
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact r

open HigherReconstruction.HRForms

theorem component_flat : HornCore.Flat (X:=X.obj) (@SetData.pull X)
    (fun v => component (S:=S) (a.pts.symm v)) := by
  intro y
  exact arc_components a ⟨y,rfl,rfl⟩

theorem seg_components (x : X.obj n) (i j : Fin (n+1)) (h : i ≤ j) :
    component (S:=S) (a.pts.symm (X.pull (pt j) x)) =
    component (S:=S) (a.pts.symm (X.pull (pt i) x)) :=
  HornCore.edge_eq (X:=X.obj) (@SetData.pull X) (@SetData.comp X)
    (component_flat a) x i j h

def componentsMap : Map X (constant (Components S)) where
  app := HornCore.extend (X:=X.obj) (@SetData.pull X) (fun v => component (S:=S) (a.pts.symm v))
  natural u x := (HornCore.natural_extend (X:=X.obj) (@SetData.pull X)
    (@SetData.comp X) (component_flat a) u x).symm

theorem componentsMap_at (x : S.V) : (componentsMap a).app 0 (a.pts x) = component (S:=S) x := by
  have h := HornCore.at_point (X:=X.obj) (@SetData.pull X)
    (g:=fun v => component (S:=S) (a.pts.symm v)) (fun v => X.id v)
  exact (congrFun h (a.pts x)).trans
    (congrArg (component (S:=S)) (a.pts.symm_apply_apply x))

#print axioms component_flat

theorem constant_arc {x y : (constant C).obj 0} (r : (constant C).Arc x y) : x = y :=
  r.property.1.symm.trans r.property.2

theorem constant_test {p q : Map X (constant C)} (he : cls p = cls q) (x : X.obj 0) :
    p.app 0 x = q.app 0 x := by
  have h := (cls_iff _ _).mp he
  clear he
  induction h with
  | rel _ _ e => exact (constant_arc (e.some.edge x)).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih hj => exact ih.trans hj

variable (b : Model T Y)

theorem constant_link (g : Map Y (constant C)) {x y : T.V} (h : T.Linked x y) :
    g.app 0 (b.pts x) = g.app 0 (b.pts y) := by
  induction h with
  | rel u v e => exact constant_arc (g.arc (b.lines u v e.some))
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih hj => exact ih.trans hj

theorem one_test (f : Map X Y) (u : S.V → T.V)
    (hu : ∀ x, b.pts (u x) = f.app 0 (a.pts x))
    (surj : Function.Surjective (preClasses f (constant (Components S)))) (x y : S.V) :
    S.Linked x y ↔ T.Linked (u x) (u y) := by
  constructor
  · have hf : u = onPoints a b f :=
      funext fun x => b.pts.injective ((hu x).trans (points a b f x).symm)
    rw [hf]
    exact Sketch.carry (onEdges a b f)
  · intro h
    obtain ⟨w,hw⟩ := surj (cls (componentsMap a))
    let g : Map Y (constant (Components S)) := Quotient.out w
    have hg : cls g = w := Quotient.out_eq w
    have he : cls (g.after f) = cls (componentsMap a) := (congrArg (preClasses f _) hg).trans hw
    have hz (v : S.V) : g.app 0 (b.pts (u v)) = component (S:=S) v := by
      rw [hu]
      exact (constant_test he (a.pts v)).trans (componentsMap_at a v)
    exact (sameComponent (S:=S) x y).mp
      ((hz x).symm.trans ((constant_link b g h).trans (hz y)))

theorem weak_links (f : Map X Y) (u : S.V → T.V)
    (hu : ∀ x, b.pts (u x) = f.app 0 (a.pts x)) (weak : Weak f) (x y : S.V) :
    S.Linked x y ↔ T.Linked (u x) (u y) :=
  one_test a b f u hu (weak _ (constant_kan _)).2 x y

#print axioms arc_components
#print axioms componentsMap
#print axioms constant_test
#print axioms one_test
#print axioms weak_links
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial.Whitehead
end
