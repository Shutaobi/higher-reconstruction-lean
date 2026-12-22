import HigherReconstruction.KZRead
import HigherReconstruction.LDChart
import HigherReconstruction.HHBCCornerPacket

/-! The raw dg category on precisely the selected objects and their
actual shifts. The raw cochain spaces may have arbitrary dimension. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap HHBarMap.DGSide
open HHPrimitive HHPrimitive.COS HHPrimitive.Anchor HHPrimitive.Anchor.Local
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical
universe u v
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 4700
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
    (S : ShiftRows D E T)

abbrev Ch (i j : Slot.{u}) := D.dg.hom (S.labels.obj j) (S.labels.obj i)

theorem id_ne (i : Slot.{u}) : D.dg.id (S.labels.obj i) ≠ 0 := by
  intro h
  apply one_ne (S.liveEnd i)
  change Assemble.put (D.dg.atLabel (S.labels.obj i)) 0 (D.dg.id (S.labels.obj i)) = 0
  rw [h,map_zero]

theorem adapted (i j : Slot.{u}) (n : ℤ) :
    ∃ (I : Type u) (B : Module.Basis I k ((Ch S i j).X n)),
      ∀ v : (Ch S i j).X n, i = j → n = 0 →
         HEq v (D.dg.id (S.labels.obj i)) → v ∈ Set.range B := by
  by_cases eq : i = j ∧ n = 0
  · obtain ⟨he,hn⟩ := eq
    subst j
    subst n
    let z : (Ch S i i).X 0 := D.dg.id (S.labels.obj i)
    let a : LinearIndepOn k id {z} := LinearIndepOn.singleton k (id_ne S i)
    refine ⟨_,Module.Basis.extend a,?_⟩
    intro v _ _ h
    have hv : v = z := eq_of_heq h
    exact ⟨⟨z,Module.Basis.subset_extend a (Set.mem_singleton z)⟩,
      (Module.Basis.extend_apply_self _ _).trans hv.symm⟩
  · exact ⟨_,Module.Free.chooseBasis k _,fun _ h h' _ => False.elim (eq ⟨h,h'⟩)⟩

def IX (i j : Slot.{u}) (n : ℤ) := (adapted S i j n).choose
def B (i j : Slot.{u}) (n : ℤ) : Module.Basis (IX S i j n) k ((Ch S i j).X n) :=
  (adapted S i j n).choose_spec.choose

theorem id_basis (i : Slot.{u}) :
    D.dg.id (S.labels.obj i) ∈ Set.range (B S i i 0) :=
  (adapted S i i 0).choose_spec.choose_spec _ rfl rfl HEq.rfl

abbrev Letter := Σ p : Slot.{u} × Slot.{u}, Σ n : ℤ, IX S p.1 p.2 n
/-- Matrix word order, as in S.typed. A raw letter at (i,j)
means a geometric map j→i. Its incidence is i,j, just as for
S.place i j n a (whose underlying pair is instead stored as (j,i)). -/
def inc : Incidence (Letter S) Slot.{u} := ⟨fun a => a.1.1,fun a => a.1.2⟩
def g (a : Letter S) : ℤ := a.2.1 - 1

def pos (i j : Slot.{u}) (n : ℤ) : IX S i j n ↪ Letter S where
  toFun a := ⟨(i,j),n,a⟩
  inj' := by
    intro a b e
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2

def encode (i j : Slot.{u}) (n : ℤ) (x : (Ch S i j).X n) : Letters k (Letter S) :=
  Finsupp.embDomain (pos S i j n) ((B S i j n).repr x)

theorem encode_atom (i j : Slot.{u}) (n : ℤ) (x : IX S i j n) :
    encode S i j n (B S i j n x) = Finsupp.single (pos S i j n x) 1 := by
  rw [encode,Module.Basis.repr_self,Finsupp.embDomain_single]

theorem encode_typed (i j : Slot.{u}) (n : ℤ) (x : (Ch S i j).X n) :
    ∀ a ∈ (encode S i j n x).support,
      ((inc S).source a = i ∧ (inc S).target a = j) ∧ g S a = n-1 := by
  intro a ha
  rw [encode,Finsupp.support_embDomain] at ha
  obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp ha
  exact ⟨⟨rfl,rfl⟩,rfl⟩

def one (i : Slot.{u}) : Letter S := pos S i i 0 (id_basis S i).choose
theorem one_at (i : Slot.{u}) :
    encode S i i 0 (D.dg.id (S.labels.obj i)) = Finsupp.single (one S i) 1 := by
  rw [← (id_basis S i).choose_spec,encode_atom]
  rfl

#print axioms Ch
#print axioms id_ne
#print axioms adapted
#print axioms IX
#print axioms B
#print axioms id_basis
#print axioms Letter
#print axioms inc
#print axioms g
#print axioms pos
#print axioms encode
#print axioms encode_atom
#print axioms encode_typed
#print axioms one
#print axioms one_at
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
