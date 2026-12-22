import HigherReconstruction.OddRoofDRLow
import HigherReconstruction.OddRoofDRCompleted

/-! Compatible completed-form simplices, restriction of global homotopy equivalences, and the selected A5 contact consequence. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded

namespace Stage
open HigherReconstruction.DiagonalTower (Cochain Chain Quasi)
variable {M r s p q : ℤ} {j l : Side} {R : Module.End k (Arrays P)}

namespace Shift.DR
set_option maxHeartbeats 1800000

section
/-! Source degree-zero forms, including the genuine dt coefficient in
degree -1 after shifting. Tensor over k with no preselected dimension bound. -/

open HigherReconstruction.OddRoof.CompletedInterval
variable {m : ℕ}
namespace Vectors

abbrev chain (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (p : ℤ) :=
  Completed (k:=k) (Weight.Trunc k I W p) (fun _ _ h => Weight.drop (k:=k) (I:=I) (W:=W) (d:=p) h)

def coefficients (k I : Type) [Field k] [DecidableEq I] (W : ℕ) (p : ℤ) :
    chain k I W p ≃ Weight.compatiblePolys k I W p := by
  let e := CompletedInterval.projective (k:=k) (Weight.Trunc k I W p)
    (fun _ _ h => Weight.drop (k:=k) (I:=I) (W:=W) (d:=p) h)
  exact e

def op (o : Weight.Labels I) (k : Type) [Field k] (W : ℕ) (p q : ℤ) (m : ℕ) :
    Weight.Trunc k I W p m →ₗ[k] Weight.Trunc k I W q m →ₗ[k] Weight.Trunc k I W (p+q) m where
  toFun x :=
    { toFun := fun y => Weight.Shell.b o x y
      map_add' := by intros; simp only [Weight.Shell.b,Weight.Shell.transport,map_add]
      map_smul' := by intros; simp only [Weight.Shell.b,Weight.Shell.transport,map_smul,RingHom.id_apply] }
  map_add' := by
    intro x z
    apply LinearMap.ext
    intro y
    change Weight.Shell.b o (x+z) y = Weight.Shell.b o x y + Weight.Shell.b o z y
    simp only [Weight.Shell.b,Weight.Shell.transport,map_add,LinearMap.add_apply]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    change Weight.Shell.b o (c • x) y = c • Weight.Shell.b o x y
    simp only [Weight.Shell.b,Weight.Shell.transport,map_smul,LinearMap.smul_apply]

omit [CharZero k] in
theorem op_at (o : Weight.Labels I) (x : Weight.Trunc k I W p m) (y : Weight.Trunc k I W q m) :
    op o k W p q m x y = Weight.Shell.b o x y := rfl

variable (u v : Left o W k)

abbrev initial (u : Left o W k) : Weight.Pos k I W 1 :=
  ⟨u.val,((Weight.point_iff o u.val).mp u.property).1⟩

def level (m : ℕ) (x : Weight.Trunc k I W 1 m ⊗[k] Polynomial k)
    (y : Weight.Trunc k I W 0 m ⊗[k] Polynomial k) : Prop :=
  Equations (V:=Weight.Trunc k I W 1 m) (U:=Weight.Trunc k I W 0 m)
    (W:=Weight.Trunc k I W 2 m) 0 0 (op o k W 1 0 m) (op o k W 1 1 m)
    (Weight.window k I W 1 m (initial u)) (Weight.window k I W 1 m (initial v)) x y

theorem level_iff (m : ℕ) (x : Weight.Trunc k I W 1 m ⊗[k] Polynomial k)
    (y : Weight.Trunc k I W 0 m ⊗[k] Polynomial k) :
    level u v m x y ↔ Weight.Shell.At o (initial u) (initial v) m
      (CompletedInterval.expand k (Weight.Trunc k I W 1 m) x)
      (CompletedInterval.expand k (Weight.Trunc k I W 0 m) y) := by
  rw [level,coefficient_iff]
  simp only [LinearMap.zero_apply,zero_add,row_swap]
  exact ⟨fun h => ⟨h.1,h.2.1.symm,h.2.2.1,fun n => by
    simpa only [Nat.cast_add,Nat.cast_one] using h.2.2.2 n⟩,
    fun h => ⟨h.zero,h.one.symm,h.curvature,fun n => by
      simpa only [Nat.cast_add,Nat.cast_one] using h.evolution n⟩⟩

#print axioms coefficients
#print axioms op_at
#print axioms level_iff
end Vectors
end


section
/-! Actual target normalized chains, all three sides. -/

open HigherReconstruction.OddRoof.CompletedInterval
variable {m : ℕ}

namespace Hochschild

abbrev chain (P : Palette k I) (j : Side) (M p : ℤ) :=
  Completed (Trunc P j M p) (fun _ _ h =>
    Submodule.factor (layer_mono P (j:=j) (M:=M) (p:=p) h))

def coefficients (P : Palette k I) (j : Side) (M p : ℤ) :
    chain P j M p ≃ compatiblePolys P j M p :=
  projective (Trunc P j M p) (fun _ _ h =>
    Submodule.factor (layer_mono P (j:=j) (M:=M) (p:=p) h))

variable (u v : Vert P j M)

abbrev initial (u : Vert P j M) : Pos P j M 1 := ⟨u.val,u.property.1⟩

def level (m : ℕ) (x : Trunc P j M 1 m ⊗[k] Polynomial k)
    (y : Trunc P j M 0 m ⊗[k] Polynomial k) : Prop :=
  Equations (V:=Trunc P j M 1 m) (U:=Trunc P j M 0 m) (W:=Trunc P j M 2 m)
    (IntervalQuotient.d P j M 0 m) (IntervalQuotient.d P j M 1 m)
    (IntervalQuotient.b P j M 1 0 m) (IntervalQuotient.b P j M 1 1 m)
    (IntervalQuotient.cut P j M 1 m (initial u)) (IntervalQuotient.cut P j M 1 m (initial v)) x y

theorem level_iff (m : ℕ) (x : Trunc P j M 1 m ⊗[k] Polynomial k)
    (y : Trunc P j M 0 m ⊗[k] Polynomial k) :
    level u v m x y ↔ IntervalQuotient.At (initial u) (initial v) m
      (expand k _ x) (expand k _ y) := by
  rw [level,coefficient_iff]
  simp only [row_range]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.zero,h.one,h.curvature,h.evolution⟩⟩

#print axioms coefficients
#print axioms level_iff
end Hochschild
end


section
/-! This is an equivalence of one-simplices with specified faces,
not just equivalence of the endpoints' path predicates. -/

open HigherReconstruction.OddRoof.CompletedInterval
variable {m : ℕ}
namespace Vectors
variable (u v : Left o W k)

abbrev Omega :=
  {z : chain k I W 1 × chain k I W 0 // ∀ m, level u v m (z.1.val m) (z.2.val m)}

def read (z : Omega u v) : PolyEdge u v :=
  ⟨coefficients k I W 1 z.val.1,coefficients k I W 0 z.val.2,
    fun m => (level_iff u v m _ _).mp (z.property m)⟩

def write (z : PolyEdge u v) : Omega u v := by
  let x := (coefficients k I W 1).symm z.gamma
  let y := (coefficients k I W 0).symm z.xi
  refine ⟨⟨x,y⟩,fun m => (level_iff u v m _ _).mpr ?_⟩
  change Weight.Shell.At o (initial u) (initial v) m
    ((coefficients k I W 1 x).val m) ((coefficients k I W 0 y).val m)
  simp only [x,y,Equiv.apply_symm_apply]
  exact z.laws m

def identify : Omega u v ≃ PolyEdge u v where
  toFun := read u v
  invFun := write u v
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact Equiv.symm_apply_apply (coefficients k I W 1) z.val.1
    exact Equiv.symm_apply_apply (coefficients k I W 0) z.val.2
  right_inv z := by
    cases z
    simp only [read,write,Equiv.apply_symm_apply]

#print axioms identify
end Vectors

namespace Hochschild
variable (u v : Vert P j M)

abbrev Omega :=
  {z : chain P j M 1 × chain P j M 0 // ∀ m, level u v m (z.1.val m) (z.2.val m)}

def read (z : Omega u v) : ArrayEdge u v :=
  ⟨coefficients P j M 1 z.val.1,coefficients P j M 0 z.val.2,
    fun m => (level_iff u v m _ _).mp (z.property m)⟩

def write (z : ArrayEdge u v) : Omega u v := by
  let x := (coefficients P j M 1).symm z.gamma
  let y := (coefficients P j M 0).symm z.xi
  refine ⟨⟨x,y⟩,fun m => (level_iff u v m _ _).mpr ?_⟩
  change IntervalQuotient.At (initial u) (initial v) m
    ((coefficients P j M 1 x).val m) ((coefficients P j M 0 y).val m)
  simp only [x,y,Equiv.apply_symm_apply]
  exact z.laws m

def identify : Omega u v ≃ ArrayEdge u v where
  toFun := read u v
  invFun := write u v
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact Equiv.symm_apply_apply (coefficients P j M 1) z.val.1
    exact Equiv.symm_apply_apply (coefficients P j M 0) z.val.2
  right_inv z := by
    cases z
    simp only [read,write,Equiv.apply_symm_apply]

#print axioms identify
end Hochschild
end


section
/-! The vertex comparison for Ω₀ = k. Both complete limits are used;
there is no exchange of the algebraic tensor with inverse limit. -/

open HigherReconstruction.OddRoof.CompletedInterval
variable {m : ℕ}

namespace Vectors

abbrev axis (k I : Type) [Field k] [DecidableEq I] (W : ℕ) :=
  Fibre (k:=k) (Weight.Trunc k I W 1)
    (fun _ _ h => Weight.drop (k:=k) (I:=I) (W:=W) (d:=1) h)

def chart (k I : Type) [Field k] [DecidableEq I] (W : ℕ) :
    Weight.Pos k I W 1 ≃ axis k I W := by
  let e := scalar (k:=k) (Weight.Trunc k I W 1)
    (fun _ _ h => Weight.drop (k:=k) (I:=I) (W:=W) (d:=1) h)
  exact (Weight.complete k I W 1).toEquiv.trans e.symm

omit [CharZero k] [Fintype I] in
theorem chart_at (x : Weight.Pos k I W 1) (m : ℕ) :
    TensorProduct.rid k (Weight.Trunc k I W 1 m) ((chart k I W x).val m) = Weight.window k I W 1 m x :=
  LinearEquiv.apply_symm_apply (TensorProduct.rid k (Weight.Trunc k I W 1 m)) (Weight.window k I W 1 m x)

def law (o : Weight.Labels I) (z : axis k I W) : Prop :=
  ∀ m, (2:k)⁻¹ • Weight.Shell.b o
    (TensorProduct.rid k (Weight.Trunc k I W 1 m) (z.val m))
    (TensorProduct.rid k (Weight.Trunc k I W 1 m) (z.val m)) = 0

theorem vertex (o : Weight.Labels I) (x : Weight.Pos k I W 1) :
    Weight.Point o W x.val ↔ law o (chart k I W x) := by
  rw [Weight.Shell.vertex_iff,law]
  simp only [chart_at]

def points (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) (W : ℕ) :
    Left o W k ≃ {z : axis k I W // law o z} := by
  let e : Left o W k ≃ {x : Weight.Pos k I W 1 // Weight.Point o W x.val} :=
    ⟨fun x => ⟨initial x,x.property⟩,fun x => ⟨x.val.val,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact e.trans ((chart k I W).subtypeEquiv (vertex o))

#print axioms chart_at
#print axioms vertex
#print axioms points
end Vectors

namespace Hochschild

abbrev axis (P : Palette k I) (j : Side) (M : ℤ) :=
  Fibre (k:=k) (Trunc P j M 1)
    (fun _ _ h => Submodule.factor (layer_mono P (j:=j) (M:=M) (p:=1) h))

def chart (P : Palette k I) (j : Side) (M : ℤ) :
    Pos P j M 1 ≃ axis P j M := by
  let e := scalar (k:=k) (Trunc P j M 1)
    (fun _ _ h => Submodule.factor (layer_mono P (j:=j) (M:=M) (p:=1) h))
  exact (complete P j M 1).toEquiv.trans e.symm

theorem chart_at (x : Pos P j M 1) (m : ℕ) :
    TensorProduct.rid k (Trunc P j M 1 m) ((chart P j M x).val m) = IntervalQuotient.cut P j M 1 m x :=
  LinearEquiv.apply_symm_apply (TensorProduct.rid k (Trunc P j M 1 m)) (IntervalQuotient.cut P j M 1 m x)

def law (z : axis P j M) : Prop :=
  ∀ m, IntervalQuotient.curv (TensorProduct.rid k (Trunc P j M 1 m) (z.val m)) = 0

theorem vertex (x : Pos P j M 1) :
    MC P j M x.val ↔ law (chart P j M x) := by
  rw [IntervalQuotient.vertex_iff,law]
  simp only [chart_at]

def points (P : Palette k I) (j : Side) (M : ℤ) :
    Vert P j M ≃ {z : axis P j M // law z} := by
  let e : Vert P j M ≃ {x : Pos P j M 1 // MC P j M x.val} :=
    ⟨fun x => ⟨initial x,x.property⟩,fun x => ⟨x.val.val,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact e.trans ((chart P j M).subtypeEquiv vertex)

#print axioms chart_at
#print axioms vertex
#print axioms points
end Hochschild
end


section
/-! Only elementary simplex operators are needed. A simplicial set is
given contravariantly on finite nonempty ordinals, Δ[1] by the maps to
[1]. For DR's t₀, t₀=0 means the second vertex, t₀=1 the first. -/

namespace Simplicial

abbrev Delta (n m : ℕ) := Fin (n+1) →o Fin (m+1)

def vertex (e : Fin 2) : Delta 0 1 := OrderHom.const _ e
def collapse : Delta 1 0 := OrderHom.const _ 0

structure SetData where
  obj : ℕ → Type
  pull : ∀ {n m}, Delta n m → obj m → obj n
  id : ∀ {n} (x : obj n), pull OrderHom.id x = x
  comp : ∀ {i j l} (u : Delta i j) (v : Delta j l) (x : obj l),
    pull u (pull v x) = pull (v.comp u) x

def SetData.Arc (X : SetData) (x y : X.obj 0) :=
  {a : X.obj 1 // X.pull (vertex 1) a = x ∧ X.pull (vertex 0) a = y}

structure Map (X Y : SetData) where
  app : ∀ n, X.obj n → Y.obj n
  natural : ∀ {n m} (u : Delta n m) (x : X.obj m), Y.pull u (app m x) = app n (X.pull u x)

variable {X Y Z : SetData}

def Map.identity (X : SetData) : Map X X := ⟨fun _ x => x,fun _ _ => rfl⟩
def Map.after (g : Map Y Z) (f : Map X Y) : Map X Z where
  app n x := g.app n (f.app n x)
  natural u x := by rw [g.natural,f.natural]

def Map.arc (f : Map X Y) {u v : X.obj 0} (a : X.Arc u v) : Y.Arc (f.app 0 u) (f.app 0 v) :=
  ⟨f.app 1 a.val,by rw [f.natural,a.property.1],by rw [f.natural,a.property.2]⟩

structure Homotopy (f g : Map X Y) where
  app : ∀ n, X.obj n → Delta n 1 → Y.obj n
  natural : ∀ {n m} (u : Delta n m) (x : X.obj m) (z : Delta m 1),
    Y.pull u (app m x z) = app n (X.pull u x) (z.comp u)
  atZero : ∀ n x, app n x (OrderHom.const _ 0) = f.app n x
  atOne : ∀ n x, app n x (OrderHom.const _ 1) = g.app n x

theorem collapse_vertex (e : Fin 2) : collapse.comp (vertex e) = OrderHom.id := by
  apply OrderHom.ext
  funext i
  apply Fin.ext
  change (0:ℕ) = i.val
  omega

def Homotopy.edge {f g : Map X Y} (H : Homotopy f g) (x : X.obj 0) :
    Y.Arc (g.app 0 x) (f.app 0 x) :=
  ⟨H.app 1 (X.pull collapse x) OrderHom.id,by
    rw [H.natural,X.comp,collapse_vertex,X.id,OrderHom.id_comp]
    exact H.atOne 0 x,by
    rw [H.natural,X.comp,collapse_vertex,X.id,OrderHom.id_comp]
    exact H.atZero 0 x⟩

structure Inverse (f : Map X Y) where
  g : Map Y X
  left : Homotopy (g.after f) (Map.identity X)
  right : Homotopy (f.after g) (Map.identity Y)

#print axioms collapse_vertex
#print axioms Map.arc
#print axioms Homotopy.edge
end Simplicial
end


section
/-! Restrict a genuine simplicial homotopy equivalence to the typed
0- and 1-simplices. No selection of components or paths is involved. -/

namespace Simplicial

structure Model (S : Sketch) (X : SetData) where
  pts : S.V ≃ X.obj 0
  lines : ∀ x y, S.E x y ≃ X.Arc (pts x) (pts y)

variable {S T : Sketch} {X Y : SetData} (a : Model S X) (b : Model T Y)
    (f : Map X Y)

def onPoints (x : S.V) : T.V := b.pts.symm (f.app 0 (a.pts x))

theorem points (x : S.V) :
    b.pts (onPoints a b f x) = f.app 0 (a.pts x) := b.pts.apply_symm_apply _

def onEdges : Sketch.Covers (X:=S) (Y:=T) (onPoints a b f) := by
  intro x y c
  refine (b.lines _ _).symm ?_
  rw [points,points]
  exact f.arc (a.lines x y c)

def backLeft (H : Inverse f) (x : S.V) : S.E x (onPoints b a H.g (onPoints a b f x)) := by
  refine (a.lines _ _).symm ?_
  rw [points,points]
  exact H.left.edge (a.pts x)

def backRight (H : Inverse f) (y : T.V) : T.E y (onPoints a b f (onPoints b a H.g y)) := by
  refine (b.lines _ _).symm ?_
  rw [points,points]
  exact H.right.edge (b.pts y)

def restrict (H : Inverse f) :
    Sketch.Return (X:=S) (Y:=T) (onPoints a b f) where
  forward := onEdges a b f
  back := onPoints b a H.g
  reverse := onEdges b a H.g
  unit x := .inl (backLeft a b f H x)
  counit y := .inl (backRight a b f H y)

theorem realize (H : Inverse f) (g : S.V → T.V) (e : ∀ x, b.pts (g x) = f.app 0 (a.pts x)) :
    Nonempty (Sketch.Return (X:=S) (Y:=T) g) := by
  have hg : g = onPoints a b f := funext fun x =>
    b.pts.injective ((e x).trans (points a b f x).symm)
  rw [hg]
  exact ⟨restrict a b f H⟩

#print axioms onEdges
#print axioms restrict
#print axioms realize
end Simplicial
end


section
/-! A checked restriction argument for the actual tensor presentations.
Full MC simplicial sets, the homotopy-equivalence theorem and Kan
Whitehead remain external; no arbitrary π₀ implication is imported. -/

namespace Simplicial
variable {X Y : SetData}

def vectors (pts : Left o W k ≃ X.obj 0)
    (lines : ∀ u v, Vectors.Omega u v ≃ X.Arc (pts u) (pts v)) :
    Model (weighted k o W) X where
  pts := pts
  lines u v := (Vectors.identify u v).symm.trans (lines u v)

def hochschild (pts : Vert P j M ≃ X.obj 0)
    (lines : ∀ u v, Hochschild.Omega u v ≃ X.Arc (pts u) (pts v)) :
    Model (arrays P j M) X where
  pts := pts
  lines u v := (Hochschild.identify u v).symm.trans (lines u v)

theorem linear_restriction (D : DRData P j l M R)
    (source : Vert P j M ≃ X.obj 0)
    (alpha : ∀ u v, Hochschild.Omega u v ≃ X.Arc (source u) (source v))
    (target : Vert P l M ≃ Y.obj 0)
    (beta : ∀ u v, Hochschild.Omega u v ≃ Y.Arc (target u) (target v))
    (f : Map X Y) (H : Inverse f) (hf : ∀ x, target (straight D x) = f.app 0 (source x)) :
    Nonempty (Sketch.Return (X:=arrays P j M) (Y:=arrays P l M) (straight D)) :=
  realize (hochschild source alpha) (hochschild target beta) f H (straight D) hf

theorem taylor_restriction (T : Series P W) (hs : Swap T) (h : Core T o)
    (source : Left o W k ≃ X.obj 0)
    (alpha : ∀ u v, Vectors.Omega u v ≃ X.Arc (source u) (source v))
    (target : Vert P .even (W:ℤ) ≃ Y.obj 0)
    (beta : ∀ u v, Hochschild.Omega u v ≃ Y.Arc (target u) (target v))
    (f : Map X Y) (H : Inverse f) (hf : ∀ x, target (push T hs h x) = f.app 0 (source x)) :
    Nonempty (Sketch.Return (X:=weighted k o W) (Y:=arrays P .even (W:ℤ)) (push T hs h)) :=
  realize (vectors source alpha) (hochschild target beta) f H (push T hs h) hf

/-- A global equivalence with prescribed action on actual vertices.
The component and edge maps are not separate inputs. -/
structure Witness {S T : Sketch} (g : S.V → T.V) where
  domain : SetData
  range : SetData
  source : Model S domain
  target : Model T range
  arrow : Map domain range
  equivalence : Inverse arrow
  vertex : ∀ x, target.pts (g x) = arrow.app 0 (source.pts x)

theorem consequence
    (h : ∀ {S T : Sketch} {g : S.V → T.V}, InstanceOf k I S T g →
      Nonempty (Witness (S:=S) (T:=T) g)) : SimplicialInput k I := by
  intro S T g i
  obtain ⟨z⟩ := h i
  exact realize z.source z.target z.arrow z.equivalence g z.vertex

#print axioms consequence
#print axioms vectors
#print axioms hochschild
#print axioms linear_restriction
#print axioms taylor_restriction
end Simplicial
end


section
/-! Acceptance on the very same selected signed chart. Both the
previous input interfaces and the concrete endpoint specialization
are consequences of the same stated simplicial theorem instance. -/


namespace Simplicial

def Equivalences (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] : Prop :=
  ∀ {S T : Sketch} {g : S.V → T.V}, InstanceOf k I S T g →
    Nonempty (Witness (S:=S) (T:=T) g)

theorem consume (dr : Equivalences k I) :
    DRComponentInput k I ∧ ∀ (P : Palette k I) (o : Weight.Labels I) (W : ℕ), DR22 P o W := by
  have h : SimplicialInput k I := consequence (k:=k) (I:=I) dr
  exact ⟨strict_input h,taylor_input h⟩

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2800000

variable {A : Star.Analytic K k}


theorem selected_compatible {J : Type} [Fintype J] [DecidableEq J]
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (s : Configuration.A5 A o P)
    (dr : Equivalences k I)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    {f : MvPowerSeries I k} {h : MvPowerSeries J k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hh : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .odd (W:ℤ)
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (oddPoint P (((Cubic.selected A o P).geometry.family P).actual (normalized L h)))) :
    Polar.Contact f h :=
  selected_from_citation (A:=A) (P:=P) (o:=o) (W:=W) (f:=f) (h:=h)
    L s (consequence (k:=k) (I:=I) dr) large hf hh path

#print axioms consume
#print axioms selected_compatible
end Simplicial
end
end Shift.DR
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end

