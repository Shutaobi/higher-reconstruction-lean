import HigherReconstruction.PeifferNodeFlat
import HigherReconstruction.PeifferNodeKernel
import HigherReconstruction.PeifferNodeSequence

/-! # Actual base-changed Čech complex on the completed node

For the pullbacks of O and O(1) we compute the kernels themselves,
not only the tensors of their polynomial sections, with the formulas
on each tensor. For all j ≥ −1 the cokernel vanishes.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]
  (r : Reflection k S) (s : r.base)

set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 900000

def Sections : Prop :=
  Change.Identifies (L:=↥(cone k)) (N:=↥r.base) (V:=Pair k 0) (W:=Laurent k)
    (baseEval r s).toRingHom (baseEval r s).toRingHom.toSemilinearMap (glue0 k) (delta k 0) ∧
  Change.Identifies (L:=↥(line k)) (N:=↥r.anti) (V:=Pair k 1) (W:=Laurent k)
    (baseEval r s).toRingHom (lineEval r s) (glue1 k) (delta k 1)

theorem sections_of_flat (p : Push r s) (fl : letI : Algebra (cone k) r.base :=
    (baseEval r s).toRingHom.toAlgebra; Module.Flat (cone k) r.base) : Sections r s := by
  constructor
  · exact Change.identifies _ _ _ _ p.1 (glue0_inj k) (exact0 k) fl
  · exact Change.identifies _ _ _ _ p.2.1 (glue1_inj k) (exact1 k) fl




section
variable {D T V W : Type u} [CommRing D] [CommRing T]
  [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W]

abbrev H1base (p : D →+* T) (d : V →ₗ[D] W) :=
  letI : Algebra D T := p.toAlgebra
  (TensorProduct D T W) ⧸ LinearMap.range (d.baseChange T)

def ZeroH1 (p : D →+* T) (d : V →ₗ[D] W) := Subsingleton (H1base p d)

theorem h1_base (p : D →+* T) (d : V →ₗ[D] W) (h : Function.Surjective d) :
    ZeroH1 p d := by
  letI : Algebra D T := p.toAlgebra
  have hs : Function.Surjective (d.baseChange T) := LinearMap.lTensor_surjective T h
  unfold ZeroH1
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (d.baseChange T)) x
  obtain ⟨b,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (d.baseChange T)) y
  apply sub_eq_zero.mp
  rw [←map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hs _)
end


structure Row (D : Type u) [CommRing D] where
  V : Type u
  W : Type u
  [a : AddCommGroup V]
  [b : AddCommGroup W]
  [m : Module D V]
  [n : Module D W]
  d : V →ₗ[D] W
  surj : Function.Surjective d
attribute [instance] Row.a Row.b Row.m Row.n

def Row.Trivial {D T : Type u} [CommRing D] [CommRing T] (c : Row D) (p : D →+* T) : Prop :=
  ZeroH1 p c.d

theorem Row.trivial {D T : Type u} [CommRing D] [CommRing T] (c : Row D) (p : D →+* T) :
    c.Trivial p := h1_base p c.d c.surj

def row (k : Type u) [Field k] (j : ℤ) (h : -1 ≤ j) : Row (cone k) where
  V := Pair k j
  W := Laurent k
  d := delta k j
  surj := onto k j h

def First : Prop := ∀ (j : ℤ) (h : -1 ≤ j), (row k j h).Trivial (baseEval r s).toRingHom

theorem first_all : First r s :=
  fun j h => Row.trivial (row k j h) (baseEval r s).toRingHom

theorem formal_sections [NeZero (2:k)] : Sections (reflection k) (formalS k) :=
  sections_of_flat _ _ pushforward flat

theorem formal_chart [NeZero (2:k)] :
    Sections (reflection k) (formalS k) ∧ First (reflection k) (formalS k) :=
  ⟨formal_sections,first_all _ _⟩

#print axioms first_all
#print axioms formal_chart
end HigherReconstruction.ResidueDual.Node.Cech

