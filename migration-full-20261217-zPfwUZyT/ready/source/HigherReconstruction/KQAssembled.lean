import HigherReconstruction.KGRoute
import HigherReconstruction.HHPeriodFree
import HigherReconstruction.KPPair

/-! The indexed dg endomorphism complexes and their finite-support total
algebras have the same individual cohomology groups, with the same unit. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalDGA DiagonalClasses DiagonalEnriched
open HHPrimitive HHBarMap HHBarMap.DGSide
universe u v
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) (n : ℤ)
attribute [local instance] ring alg

def onCycle : cycles A.c n →ₗ[k] At.cycles (W A) (d A) n :=
  ((put A n).comp (cycles A.c n).subtype).codRestrict _ (by
    intro x
    refine ⟨⟨x.val,rfl⟩,?_⟩
    change d A (put A n x.val) = 0
    rw [d_put,show A.c.d n x.val = 0 from x.property,map_zero])

theorem cycle_exact (x : cycles A.c n) :
    onCycle A n x ∈ At.boundaries (W A) (d A) n ↔ x ∈ exacts A.c n := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, n = i+1 := ⟨n-1,by omega⟩
  change (∃ y ∈ W A (i+1-1), d A y = put A (i+1) x.val) ↔
    x.val ∈ boundaries A.c (i+1)
  rw [add_sub_cancel_right,boundary_at]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,h⟩
    rw [d_put] at h
    exact ⟨a,put_inj A _ h⟩
  · rintro ⟨a,ha⟩
    exact ⟨put A i a,⟨a,rfl⟩,by rw [d_put,ha]⟩

def onGrade : H A.c n →ₗ[k] COS.H (dg A) n :=
  (exacts A.c n).mapQ (At.boundaries (W A) (d A) n) (onCycle A n)
    (fun x hx => (cycle_exact A n x).mpr hx)

theorem bijective : Function.Bijective (onGrade A n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := (exacts A.c n).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((cycle_exact A n x).mp ((Submodule.Quotient.mk_eq_zero _).mp hx))
  · intro y
    obtain ⟨y,rfl⟩ := (At.boundaries (W A) (d A) n).mkQ_surjective y
    obtain ⟨a,ha⟩ := y.property.1
    have h : d A y.val = 0 := y.property.2
    rw [← ha,d_put,← map_zero (put A (n+1))] at h
    let z : cycles A.c n := ⟨a,put_inj A _ h⟩
    exact ⟨cls A.c n z,congrArg (At.boundaries (W A) (d A) n).mkQ
      (show onCycle A n z = y from Subtype.ext ha)⟩

def grade : H A.c n ≃ₗ[k] COS.H (dg A) n :=
  LinearEquiv.ofBijective (onGrade A n) (bijective A n)

theorem grade_class (x : cycles A.c n) :
    grade A n (cls A.c n x) = Periodic.cls (dg A) n (onCycle A n x) := rfl

theorem grade_one :
    grade A 0 (cls A.c 0 ⟨A.u,A.du⟩) = Periodic.cls (dg A) 0 (Periodic.unitCy (dg A)) := rfl

theorem grade_ident {S : Type v} (L : Table.{u,u,v} k S) (x : S) :
    grade (L.atLabel x) 0 (L.ident x) =
      Periodic.cls (dg (L.atLabel x)) 0 (Periodic.unitCy (dg (L.atLabel x))) := rfl

#print axioms onCycle
#print axioms cycle_exact
#print axioms onGrade
#print axioms bijective
#print axioms grade
#print axioms grade_class
#print axioms grade_one
#print axioms grade_ident
end HigherReconstruction.PointRecovery.Morita.Assemble
end

/-! The unit of every selected assembled zigzag travels to the cohomology
class of the actual identity at the chosen object. No global family of
strictly unital minimal models on acyclic algebras is required. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open HHPrimitive HHPrimitive.COS
open HigherReconstruction.Periodic (cls unitCy)
universe u v
set_option maxHeartbeats 1050000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 140000
variable {k : Type u} [Field k] {X Y : AlgebraDG k}

theorem edge_ident (e : Edge X Y) :
    e.equiv 0 (cls X 0 (unitCy X)) = cls Y 0 (unitCy Y) := by
  exact congrArg (cls Y 0)
    (show e.f.cycles 0 (unitCy X) = unitCy Y from Subtype.ext (map_one e.f.alg))

theorem path_ident (p : COS.Zigzag X Y) :
    p.equiv 0 (cls X 0 (unitCy X)) = cls Y 0 (unitCy Y) := by
  induction p with
  | nil => rw [COS.Zigzag.equiv_nil]; rfl
  | fwd p e ih =>
    rw [COS.Zigzag.equiv_fwd,LinearEquiv.trans_apply,ih,edge_ident]
  | bwd p e ih =>
    rw [COS.Zigzag.equiv_bwd,LinearEquiv.trans_apply,ih]
    exact (e.equiv 0).symm_apply_eq.mpr (edge_ident e).symm

variable {S : Type v} {L : Table.{u,u,v} k S} {y : S}
    (p : COS.Zigzag X (dg (L.atLabel y)))

def readPath (L : Table.{u,u,v} k S) (y : S)
    (p : COS.Zigzag X (dg (L.atLabel y))) (i : ℤ) :
    COS.H X i ≃ₗ[k] L.Hom y y i :=
  (p.equiv i).trans (grade (L.atLabel y) i).symm

theorem read_one :
    readPath L y p 0 (cls X 0 (unitCy X)) = L.ident y := by
  rw [readPath,LinearEquiv.trans_apply,path_ident,← grade_ident]
  exact (grade (L.atLabel y) 0).symm_apply_apply (L.ident y)

def Marked (Z : AlgebraDG k) (B : Table.{u,u,v} k S) (x : S)
    (f : COS.H Z 0 ≃ₗ[k] B.Hom x x 0) : Prop :=
  f (cls Z 0 (unitCy Z)) = B.ident x

def Marks (B : Table.{u,u,v} k S) (x : S) (q : COS.Zigzag X (dg (B.atLabel x))) : Prop :=
  Marked X B x (readPath B x q 0)

theorem read_marked : Marks L y p := read_one (L:=L) (y:=y) p

#print axioms Marks
#print axioms Marked
#print axioms read_marked

include p in
theorem read_alive (hy : L.ident y ≠ 0) : cls X 0 (unitCy X) ≠ 0 := by
  intro h
  exact hy ((read_one (L:=L) (y:=y) p).symm.trans ((congrArg (readPath L y p 0) h).trans (map_zero _)))

include p in
theorem read_live (hy : L.ident y ≠ 0) : Nontrivial (COS.H X 0) :=
  ⟨_,0,read_alive (L:=L) (y:=y) p hy⟩

include p in
theorem read_finite (hf : ∀ i, FiniteDimensional k (L.Hom y y i)) (i : ℤ) :
    FiniteDimensional k (COS.H X i) := by
  haveI := hf i
  exact Module.Finite.of_surjective (readPath L y p i).symm.toLinearMap
    (readPath L y p i).symm.surjective

#print axioms edge_ident
#print axioms path_ident
#print axioms readPath
#print axioms read_one
#print axioms read_alive
#print axioms read_live
#print axioms read_finite
end HigherReconstruction.PointRecovery.Morita.Assemble
end

/-! The two live source algebras for the selected §3.2 zigzags, with
both cohomology identifications explicitly marked, on the *same* T. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HigherReconstruction.Periodic (cls unitCy)
universe u
set_option maxRecDepth 5300
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 145000
variable {k : Type u} [Field k] {I I' : Type u}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
    [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
    {S : Singularity k R₀} {S' : Singularity k R₁}
    {b : I → P k I} {b' : I' → P k I'}
    {r : Route S'.supported S.supported} {T : S.supported.Obj}
    (h : AtRegular (S:=S) (S':=S') r b b' T)

local notation "X₀" => Assemble.dg (HExt.model b false)
local notation "X₁" => Assemble.dg (HExt.model b' false)

def pi₀ (n : ℤ) : COS.H X₀ n ≃ₗ[k] S.supported.dg.Hom S.marked S.marked n :=
  Assemble.readPath S.supported.dg S.marked h.left.some n

def pi₁ (n : ℤ) : COS.H X₁ n ≃ₗ[k] S.supported.dg.Hom T T n :=
  Assemble.readPath S.supported.dg T h.right.some n

theorem mark₀ : Assemble.Marks S.supported.dg S.marked h.left.some :=
  Assemble.read_marked (L:=S.supported.dg) (y:=S.marked) h.left.some

theorem mark₁ : Assemble.Marks S.supported.dg T h.right.some :=
  Assemble.read_marked (L:=S.supported.dg) (y:=T) h.right.some

include h in
theorem live : Nontrivial (COS.H X₀ 0) ∧ Nontrivial (COS.H X₁ 0) :=
  ⟨Assemble.read_live (L:=S.supported.dg) (y:=S.marked) h.left.some h.rows.some.marks_live.1,
    Assemble.read_live (L:=S.supported.dg) (y:=T) h.right.some h.rows.some.marks_live.2⟩

include h in
theorem finite (n : ℤ) : FiniteDimensional k (COS.H X₀ n) ∧ FiniteDimensional k (COS.H X₁ n) :=
  ⟨Assemble.read_finite (L:=S.supported.dg) (y:=S.marked) h.left.some
      (h.image.finite _ (.inl rfl) _ (.inl rfl)) n,
    Assemble.read_finite (L:=S.supported.dg) (y:=T) h.right.some
      (h.image.finite _ (.inr rfl) _ (.inr rfl)) n⟩

#print axioms pi₀
#print axioms pi₁
#print axioms mark₀
#print axioms mark₁
#print axioms live
#print axioms finite
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end
