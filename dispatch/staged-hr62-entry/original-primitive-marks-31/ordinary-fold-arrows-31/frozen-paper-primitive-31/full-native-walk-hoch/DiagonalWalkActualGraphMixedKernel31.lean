import HigherReconstruction.DiagonalWalkActualCochainRestriction31
import HigherReconstruction.DiagonalWalkTransfer

/-! The actual mixed graph complex is the actual common kernel of
the two pure-rail restrictions. Its coefficient characterization
and stability under d do not assume a mapping-cylinder equivalence. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch DiagonalTower
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable {F : L.Embedding M} {r : ℤ}
set_option maxHeartbeats 1430000
set_option synthInstance.maxHeartbeats 151000

theorem actualWalkPull31_zero_iff (q : Total F) (f : multilinearTerms31 M r) :
    actualWalkPull31 q r f=0 ↔
      ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+r=n),
        rawCoeff31 f.val (w.map F) (by rw [deg_map];exact h)=0 := by
  constructor
  · intro h x y n w e
    have h₀ : rawPull31 q r f.val=0 := congrArg Subtype.val h
    have h₁ : rawCoeff31 (rawPull31 q r f.val) w e=0 :=
      (congrArg (rawCoeffEval31 w e) h₀).trans (map_zero _)
    exact (rawPull31_fits q f.val w e).symm.trans
      ((congrArg (F.push x y n) h₁).trans (map_zero _))
  · intro h
    apply Subtype.ext
    funext x y w
    change rawCoeff31 (rawPull31 q r f.val) w rfl=0
    apply (q x y (w.deg+r)).injective
    exact (rawPull31_fits q f.val w rfl).trans
      ((h w rfl).trans (map_zero _).symm)

variable (F)
local notation "B" => (Table.Graph.glue F)

def actualGraphRailRestriction31 (r : ℤ) :
    multilinearTerms31 B r →ₗ[k] (multilinearTerms31 L r × multilinearTerms31 M r) :=
  (actualWalkPull31 (left_total F) r).prod (actualWalkPull31 (right_total F) r)

def actualGraphMixedKer31 (r : ℤ) : Submodule k (multilinearTerms31 B r) :=
  (actualGraphRailRestriction31 F r).ker

theorem actualGraphMixedKer_mem31 (r : ℤ) (f : multilinearTerms31 B r) :
    f ∈ actualGraphMixedKer31 F r ↔
      actualWalkPull31 (left_total F) r f=0 ∧ actualWalkPull31 (right_total F) r f=0 := by
  change actualGraphRailRestriction31 F r f=0 ↔ _
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · rintro ⟨hL,hR⟩
    exact Prod.ext hL hR

theorem actualGraphMixedKer_diff31 (r : ℤ) (f : multilinearTerms31 B r)
    (h : f ∈ actualGraphMixedKer31 F r) :
    multilinearDiff31 B r f ∈ actualGraphMixedKer31 F (r+1) := by
  obtain ⟨hL,hR⟩ := (actualGraphMixedKer_mem31 F r f).mp h
  apply (actualGraphMixedKer_mem31 F (r+1) _).mpr
  constructor
  · rw [← actualWalkPull31_comm, hL, map_zero]
  · rw [← actualWalkPull31_comm, hR, map_zero]

def actualGraphMixedCochain31 : Cochain.{u,max u v w t} k where
  X r := actualGraphMixedKer31 F r
  d r := ((multilinearDiff31 B r).comp (actualGraphMixedKer31 F r).subtype).codRestrict
    (actualGraphMixedKer31 F (r+1)) (fun f => actualGraphMixedKer_diff31 F r f.val f.property)
  dd _ f := Subtype.ext (multilinearDiff31_square f.val)

#print axioms actualWalkPull31_zero_iff
#print axioms actualGraphMixedKer_mem31
#print axioms actualGraphMixedKer_diff31
#print axioms actualGraphMixedCochain31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
