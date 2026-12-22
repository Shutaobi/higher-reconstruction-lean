import HigherReconstruction.DiagonalStrictFrame

/-! # The induced map is a dg map with its original unit and products -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA StrictDG
universe u v
variable {k : Type u} {A B : Type v} [Field k] {g : A → ℤ} {h : B → ℤ}
    {D : RawDG k g} {E : RawDG k h} {p q : ℤ}
    {U V : DiagonalDGA.Algebra.{u,max u v} k}
    (F : Frame D U) (G : Frame E V) (α : Morphism (RingHom.id k) U V)

theorem induced_product (x y : L k A) :
    E.mul (F.onLetters G α x) (F.onLetters G α y) = F.onLetters G α (D.mul x y) := by
  induction x using letter_ind with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | smul c i ih => simp only [map_smul,LinearMap.smul_apply,ih]
  | basis i =>
    obtain ⟨a,ha⟩ := F.get (atom_grade g i)
    induction y using letter_ind with
    | zero => simp
    | add u v hu hv => simp only [map_add,hu,hv]
    | smul c u hu => simp only [map_smul,hu]
    | basis j =>
      obtain ⟨b,hb⟩ := F.get (atom_grade g j)
      rw [← ha,← hb,F.on_encode,F.on_encode,← G.mul rfl,← F.mul rfl,F.on_encode,chainOf_mul]

def strict : StrictDG D E where
  f := F.onLetters G α
  grade := F.induced_grade G α
  chain := F.induced_chain G α
  product := F.induced_product G α

theorem strict_encode (x : U.c.X p) :
    (F.strict G α).f (F.encode p x) = G.encode p ((chainOf α).app p x) :=
  F.on_encode G α x

theorem strict_unit : (F.strict G α).f F.unit.e = G.unit.e := by
  change (F.strict G α).f (F.encode 0 U.u) = G.encode 0 V.u
  rw [F.strict_encode,show (chainOf α).app 0 U.u = V.u from α.one]

theorem strict_injective (hi : ∀ n, Function.Injective (α.f.app n)) :
    Function.Injective (F.strict G α).f := by
  apply StrictDG.injective_of_grade
  intro i x hx he
  obtain ⟨a,rfl⟩ := F.get hx
  rw [F.strict_encode] at he
  have hj : Function.Injective ((chainOf α).app (i+1)) := hi _
  have ez := hj ((G.injective _ (he.trans (map_zero _).symm)).trans (map_zero _).symm)
  rw [ez,map_zero]

#print axioms strict
#print axioms strict_unit
#print axioms strict_injective
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
