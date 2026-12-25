import HigherReconstruction.PaperJoins.Sec081ActualProperGDFromBothCrepancyIso
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Factor the previously accepted independent Hom/Čech reads into actual
standard derived-category operations, on the literal same signed End and
trace-dual complexes. No base-to-source comparison, self-duality or
vanishing is a premise. The named derived and Čech model laws here are
generic mathematical inputs (Stacks 06Z0, 01X8, 01XH, 08DQ, 09M4), not
claims of a native implementation of D(Mod R) or D_QC. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
universe u v w
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

structure NativeGDStrictCochain81 (R : Type u) [CommRing R] where
  C : ℕ → Type u
  [add : ∀ n, AddCommGroup (C n)]
  [modC : ∀ n, Module R (C n)]
  d : ∀ n, C n →ₗ[R] C (n+1)
  sq : ∀ n, (d (n+1)).comp (d n) = 0
attribute [instance] NativeGDStrictCochain81.add NativeGDStrictCochain81.modC

variable (R : Type u) [CommRing R]

/-- A named genuine derived category of R-modules. Complex reads apply to
every literal strict nonnegative cochain, and augmentation reads only to
an actual exact augmented row. They cannot impose extra vanishing. -/
structure NativeGDModuleDerivedChoice81 where
  D : Type v
  [cat : Category.{w} D]
  [add : Preadditive D]
  [lin : Linear R D]
  degree : ∀ (M : Type u) [AddCommGroup M] [Module R M], D
  shift : ℤ → D ⥤ D
  complex : NativeGDStrictCochain81 R → D
  H : ℤ → D → ModuleCat.{u} R
  Hiso : ∀ (n : ℤ) {X Y : D}, (X ≅ Y) → (H n X) ≃ₗ[R] (H n Y)
  augment : ∀ (C : NativeGDStrictCochain81 R)
    (M : Type u) [AddCommGroup M] [Module R M] (i : M →ₗ[R] C.C 0),
    Augmented i (C.d 0) (fun n => C.d (n+1)) →
      (degree M ≅ complex C)
  Hzero : ∀ C : NativeGDStrictCochain81 R,
    (H 0 (complex C)) ≃ₗ[R] ↥(LinearMap.ker (C.d 0))
  Hpositive : ∀ (C : NativeGDStrictCochain81 R) (n : ℕ),
    (H ((n:ℤ)+1) (complex C)) ≃ₗ[R] Coh (C.d n) (C.d (n+1))
  homZero : ∀ (M : Type u) [AddCommGroup M] [Module R M],
    Module.Dual R M ≃ₗ[R] (degree M ⟶ degree R)
attribute [instance] NativeGDModuleDerivedChoice81.cat NativeGDModuleDerivedChoice81.add
  NativeGDModuleDerivedChoice81.lin

/-- The usual module derived Hom identification from the actual finite
free syzygy resolution. Depth.Trace.cochain R n M is Ext^{n+1}. -/
structure NativeGDModulePositiveChoice81 [IsNoetherianRing R]
    (A : NativeGDModuleDerivedChoice81.{u,v,w} R) where
  homPositive : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℕ),
    Depth.Trace.cochain R n M ≃
      (A.degree M ⟶ (A.shift ((n:ℤ)+1)).obj (A.degree R))

variable {R}
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
variable (P : NativeActualCechLocalizedFaces U T) (a : R →+* chartRing (⊤ : X.Opens))

/-- The exact native signed End cochain, not another abstract complex. -/
def nativeGDActualEndCochain81 : NativeGDStrictCochain81 R := by
  letI : ∀ s, Module R (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
  exact { C := Slots (NativeActualCechEndSlot U T)
          add := fun _ => inferInstance
          modC := fun _ => inferInstance
          d := P.signedEndDelta a
          sq := fun n => (P.nonemptyRestrictions a).asStrict.delta_square n }

/-- Same native dual covectors and sign convention used by the original
trace comparison. The square is proved by the actual strict faces. -/
def nativeGDActualDualCochain81 : NativeGDStrictCochain81 R := by
  letI : ∀ s, Module R (NativeActualCechCovectorSlot U T s) := fun s =>
    nativeActualCechCovectorBaseModule a U T s
  exact { C := Slots (NativeActualCechCovectorSlot U T)
          add := fun _ => inferInstance
          modC := fun _ => inferInstance
          d := P.signedTraceDualDelta a
          sq := fun n => (P.traceDualRestrictions a).asStrict.delta_square n }

def nativeActualGDPreIsoLinear81 {C : Type v} [Category.{w} C]
    [Preadditive C] [Linear R C] {A B : C} (Z : C) (i : A ≅ B) :
    (B ⟶ Z) ≃ₗ[R] (A ⟶ Z) where
  toFun f := i.hom ≫ f
  invFun g := i.inv ≫ g
  left_inv f := by simp
  right_inv g := by simp
  map_add' f g := by
    simp
  map_smul' r f := by
    change i.hom ≫ (r • f) = r • (i.hom ≫ f)
    simp

variable {Y : Scheme.{u}} (f : X ⟶ Y)
variable (Yq : NativeActualSchemeQCReadForDuality81.{u,v,w} Y)
variable (Xq : NativeActualSchemeQCReadForDuality81.{u,v,w} X)
variable (G : NativeActualNamedProperShriekRead81 f Yq Xq)
variable [Preadditive Yq.QC] [Linear R Yq.QC]
variable [Preadditive Xq.QC] [Linear R Xq.QC]

/-- The standard affine derived and global derived model reads.
Choose the actual locally free sheaf E=End(T), and its actual dual.
The dual chart and face reads pin the dual to the same native trace
covector complex. The named proper push-Cech and dual-Cech computations
are independent of each other and of f!. -/
structure NativeProperEndNamedDerivedReads81 where
  A : NativeGDModuleDerivedChoice81.{u,v,w} R
  op : NativeActualGDTraceEndOperand81 P
  dual : NativeActualQCModules X
  dualChart : ∀ s : Finset (Fin m), s.Nonempty →
    (chartSections (nativeAtlasFiniteIntersection U s) dual.obj) ≃ₗ[
      X.presheaf.obj (Opposite.op (nativeAtlasFiniteIntersection U s))]
       NativeActualCechCovectorSlot U T s
  dualFace : ∀ {s t : Finset (Fin m)} (hs : s.Nonempty) (ht : t.Nonempty)
    (h : s ⊆ t) (z : chartSections (nativeAtlasFiniteIntersection U s) dual.obj),
    dualChart t ht (nativeActualSectionsRestriction (nativeAtlasFiniteIntersection U s)
      (nativeAtlasFiniteIntersection U t) (nativeAtlasFiniteIntersection_subset U h)
      dual.obj z) = P.traceDualFace hs ht h (dualChart s hs z)
  affine : Yq.QC ≌ A.D
  affineHom : ∀ X Y : Yq.QC, (X ⟶ Y) ≃ₗ[R] (affine.functor.obj X ⟶ affine.functor.obj Y)
  affineHomRead : ∀ (X Y : Yq.QC) (z : X ⟶ Y), affineHom X Y z = affine.functor.map z
  structureRead : affine.functor.obj Yq.O ≅ A.degree R
  affineShift : ∀ (n : ℤ) (Z : Yq.QC),
    affine.functor.obj ((Yq.read.shift n).obj Z) ≅ (A.shift n).obj (affine.functor.obj Z)
  pushCech : affine.functor.obj (G.push.obj (Xq.read.degree.obj op.E)) ≅
    A.complex (nativeGDActualEndCochain81 P a)
  global : Xq.QC ⥤ A.D
  dualCech : global.obj (Xq.read.degree.obj dual) ≅
    A.complex (nativeGDActualDualCochain81 P a)
  /-- Perfect duality Hom(E,O)=H^0(RΓ(E∨)); here E is the actual End sheaf. -/
  perfectZero : (Xq.read.degree.obj op.E ⟶ Xq.O) ≃ₗ[R]
    (A.H 0 (global.obj (Xq.read.degree.obj dual)))
  adjAdd : ∀ (x y : G.push.obj (Xq.read.degree.obj op.E) ⟶ Yq.O),
    G.rightAdjoint.homEquiv _ _ (x+y) =
      G.rightAdjoint.homEquiv _ _ x + G.rightAdjoint.homEquiv _ _ y
  adjSmul : ∀ (r : R) (x : G.push.obj (Xq.read.degree.obj op.E) ⟶ Yq.O),
    G.rightAdjoint.homEquiv _ _ (r • x) = r • G.rightAdjoint.homEquiv _ _ x

variable {f Yq Xq G P a}
namespace NativeProperEndNamedDerivedReads81
variable (L : NativeProperEndNamedDerivedReads81 (P:=P) (a:=a) (f:=f) (Yq:=Yq) (Xq:=Xq) (G:=G))

/-- After the actual original augmented row has been established,
an ordinary derived complex computation gives the degree-zero module.
Neither self-duality nor the Ext-to-Čech comparison appears here. -/
def pushDegree (row : nativeActualOriginalAugmentedRow P a) :
    letI := nativeActualGlobalEndBaseAlgebra a T
    L.affine.functor.obj (G.push.obj (Xq.read.degree.obj L.op.E)) ≅ L.A.degree (End T) := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra R (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  let C := nativeGDActualEndCochain81 P a
  let j := L.A.augment C (End T) (nativeActualCechOriginalAugmentation T U a).toLinearMap row
  exact L.pushCech.trans j.symm

def zeroReads : NativeActualProperEndZeroGDReads81 f Yq Xq G P a := by
  refine { op := L.op
           baseZero := ?_
           sourceZero := ?_
           adjZero := { toEquiv := G.rightAdjoint.homEquiv _ _
                        map_add' := L.adjAdd
                        map_smul' := L.adjSmul }
           adjZeroRead := fun _ => rfl }
  · letI := nativeActualGlobalEndBaseAlgebra a T
    intro row
    exact (L.A.homZero (End T)).trans
      ((nativeActualGDPreIsoLinear81 (R:=R) _ (L.pushDegree row)).trans
        ((nativeActualGDPostIsoLinear81 (R:=R) _ _ _ L.structureRead.symm).trans
          (L.affineHom _ _).symm))
  · letI : ∀ s, Module R (NativeActualCechCovectorSlot U T s) :=
      fun s => nativeActualCechCovectorBaseModule a U T s
    exact L.perfectZero.trans ((L.A.Hiso 0 L.dualCech).trans
      (L.A.Hzero (nativeGDActualDualCochain81 P a)))

end NativeProperEndNamedDerivedReads81

variable [IsNoetherianRing R]
variable (L : NativeProperEndNamedDerivedReads81 (P:=P) (a:=a) (f:=f) (Yq:=Yq) (Xq:=Xq) (G:=G))

/-- Positive-degree standard derived Hom and perfect duality. The global
Hom is read first, independently of the actual signed Čech slots. -/
structure NativeProperEndNamedPositiveReads81 where
  pos : NativeGDModulePositiveChoice81 R L.A
  perfectPositive : ∀ n : ℕ,
    (Xq.read.degree.obj L.op.E ⟶ (Xq.read.shift ((n:ℤ)+1)).obj Xq.O) ≃
      (L.A.H ((n:ℤ)+1) (L.global.obj (Xq.read.degree.obj L.dual)))
  shiftUnit : ∀ n : ℤ, G.upper.obj ((Yq.read.shift n).obj Yq.O) ≅
      (Xq.read.shift n).obj (G.upper.obj Yq.O)

def NativeProperEndNamedPositiveReads81.independentReads
    (B : NativeProperEndNamedPositiveReads81 L)
    (fin : letI := nativeActualGlobalEndBaseAlgebra a T; Module.Finite R (End T)) :
    NativeActualProperEndIndependentGDReads81 f Yq Xq G P a fin := by
  refine { toNativeActualProperEndZeroGDReads81 := L.zeroReads
           basePositive := ?_
           sourcePositive := ?_
           shiftUnit := B.shiftUnit }
  · letI := nativeActualGlobalEndBaseAlgebra a T
    letI := fin
    intro row n
    let z : L.affine.functor.obj ((Yq.read.shift ((n:ℤ)+1)).obj Yq.O) ≅
        (L.A.shift ((n:ℤ)+1)).obj (L.A.degree R) :=
      (L.affineShift _ _).trans ((L.A.shift _).mapIso L.structureRead)
    exact (B.pos.homPositive (End T) n).trans
      ((nativeActualGDPreIsoLinear81 (R:=R) _ (L.pushDegree row)).toEquiv.trans
        ((nativeActualGDPostIsoEquiv81 _ _ _ z.symm).trans
          (L.affineHom _ _).symm.toEquiv))
  · intro n
    exact (B.perfectPositive n).trans
      ((L.A.Hiso ((n:ℤ)+1) L.dualCech).toEquiv.trans
        (L.A.Hpositive (nativeGDActualDualCochain81 P a) n).toEquiv)

#print axioms nativeGDActualEndCochain81
#print axioms nativeGDActualDualCochain81
#print axioms NativeProperEndNamedDerivedReads81.pushDegree
#print axioms NativeProperEndNamedDerivedReads81.zeroReads
#print axioms NativeProperEndNamedPositiveReads81.independentReads
end HigherReconstruction.D5ActualAffine
end
