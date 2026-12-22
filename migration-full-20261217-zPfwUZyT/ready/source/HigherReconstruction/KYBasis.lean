import HigherReconstruction.KXMark
import HigherReconstruction.KTRoof
/-! Raw identity coordinates on the selected *cochain* objects, not
merely on the finite-dimensional transferred cohomology. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FourBases
open PointRecovery.Morita DiagonalEnriched DiagonalTower DiagonalClasses
open scoped Classical
universe u v
variable {k : Type u} [Field k] {M : Category.{u,u,v} k} {X : Fin 4 → M.Obj}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 148000
set_option maxRecDepth 4950

theorem raw_ne {e : M.Obj} (live : M.dg.ident e ≠ 0) : M.dg.id e ≠ 0 := by
  intro h
  have e0 : (⟨M.dg.id e,M.dg.closed e⟩ : cycles (M.dg.hom e e) 0) = 0 :=
    Subtype.ext h
  exact live ((congrArg (cls (M.dg.hom e e) 0) e0).trans (map_zero _))

def preferred (M : Category.{u,u,v} k) (X : Fin 4 → M.Obj)
    (i j : Fin 4) (n : ℤ) : cell M X i j n :=
  if h : i = j ∧ n = 0 then by
    obtain ⟨hij,hn⟩ := h
    subst j
    subst n
    exact M.dg.id (X i)
  else 0

theorem preferred_id (i : Fin 4) : preferred M X i i 0 = M.dg.id (X i) := by
  rw [preferred,dif_pos (And.intro rfl rfl)]

def seed {V : Type u} [AddCommGroup V] (v : V) : Set V := if v = 0 then ∅ else {v}

theorem seed_independent {V : Type u} [AddCommGroup V] [Module k V]
    (v : V) : LinearIndepOn k id (seed v) := by
  by_cases h : v = 0
  · rw [seed,if_pos h]
    exact linearIndepOn_empty _ _
  · rw [seed,if_neg h]
    exact LinearIndepOn.singleton k h

def picked (M : Category.{u,u,v} k) (X : Fin 4 → M.Obj) : FourBases M X where
  index i j n := (seed_independent (k:=k) (preferred M X i j n)).extend (Set.subset_univ _)
  basis i j n := Module.Basis.extend (seed_independent (k:=k) (preferred M X i j n))

theorem has_id {i : Fin 4} (live : M.dg.ident (X i) ≠ 0) :
    M.dg.id (X i) ∈ Set.range ((picked M X).basis i i 0) := by
  have h : M.dg.id (X i) ∈ seed (preferred M X i i 0) := by
    rw [preferred_id,seed,if_neg (raw_ne live)]
    exact Set.mem_singleton _
  let t := seed_independent (k:=k) (preferred M X i i 0)
  exact ⟨⟨_,Module.Basis.subset_extend t h⟩,Module.Basis.extend_apply_self _ _⟩

#print axioms raw_ne
#print axioms preferred
#print axioms preferred_id
#print axioms seed
#print axioms seed_independent
#print axioms picked
#print axioms has_id
end HigherReconstruction.ContactDescent.Small.SelectedCells.FourBases

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.PointedRoof
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet
universe u w
set_option maxHeartbeats 1300000
set_option maxRecDepth 4900
set_option synthInstance.maxHeartbeats 165000
variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
    {S : Singularity k R} {M : Category.{u,u,u+1} k} {e : M.Obj}
    [CharZero k] {I : Type u} [Fintype I] [DecidableEq I]
    {J : Type w} [Fintype J] {A : Split k I J} {a : R ≃ₐ[k] Hyp A.potential}

theorem alive (F : PointedRoof S M e) (con : M.dg.Pretriangulated)
    (U : Comparison A a S) (nz : A.potential ≠ 0) : M.dg.ident e ≠ 0 := by
  let r := F.realizes con (U.eligible nz)
  exact (r.route.unit_alive r.mark).mp
    (U.to_full.alive (A.preserves_nonzero nz) A.normalized.chart.h A.normalized.chart.hb)

#print axioms alive
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.PointedRoof
end
