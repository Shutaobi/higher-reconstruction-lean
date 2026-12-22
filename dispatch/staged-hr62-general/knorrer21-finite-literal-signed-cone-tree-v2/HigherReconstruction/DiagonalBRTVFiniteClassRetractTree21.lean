import HigherReconstruction.DiagonalBRTVFiniteWitnessTree21
import HigherReconstruction.DiagonalBRTVAdmit

/-! The generic tree specialized to an abstract actual Table: retracts retain
their two classes and integral degrees, and cones retain their actual cycles. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)

structure FiniteClassRetract21 (X Y : S) where
  degree : ℤ
  inc : L.Hom X Y degree
  proj : L.Hom Y X (-degree)
  equation : L.comp (neg_add_cancel degree) proj inc = L.ident X

variable (endpoint : {X Y : S} → L.ZMap X Y 0 → S)

abbrev FiniteClassTree21 (K X : S) :=
  FiniteWitnessTree21 K (L.FiniteClassRetract21) (fun X Y => L.ZMap X Y 0)
    (fun _ _ c => endpoint c) X

variable {K X Y Z : S}

theorem finiteClassTree_nonempty_seed21 (K : S) :
    Nonempty (L.FiniteClassTree21 endpoint K K) := ⟨FiniteWitnessTree21.seed⟩

theorem finiteClassTree_ofGrSplit21 {n : ℤ} (e : L.GrSplit X Y n)
    (h : Nonempty (L.FiniteClassTree21 endpoint K Y)) :
    Nonempty (L.FiniteClassTree21 endpoint K X) := by
  obtain ⟨i,p,eq⟩ := e
  obtain ⟨t⟩ := h
  exact ⟨FiniteWitnessTree21.retract ⟨n,i,p,eq⟩ t⟩

theorem finiteClassTree_ofStandardCone21 (c : L.ZMap X Y 0)
    (hx : Nonempty (L.FiniteClassTree21 endpoint K X))
    (hy : Nonempty (L.FiniteClassTree21 endpoint K Y)) :
    Nonempty (L.FiniteClassTree21 endpoint K (endpoint c)) := by
  obtain ⟨t⟩ := hx
  obtain ⟨u⟩ := hy
  exact ⟨FiniteWitnessTree21.standardCone c t u⟩

theorem finiteClassTree_ofMatchedCone21 (c : L.ZMap X Y 0)
    (m : L.Match (endpoint c) Z)
    (hx : L.FiniteClassTree21 endpoint K X) (hy : L.FiniteClassTree21 endpoint K Y) :
    Nonempty (L.FiniteClassTree21 endpoint K Z) :=
  L.finiteClassTree_ofGrSplit21 endpoint
    (show L.GrSplit Z (endpoint c) 0 from ⟨degreeZero m.g,degreeZero m.f,m.fg⟩)
    (L.finiteClassTree_ofStandardCone21 endpoint c ⟨hx⟩ ⟨hy⟩)

theorem finiteClassTree_toHull21
    (h : ∀ {A B : S} (c : L.ZMap A B 0), HasCone c (endpoint c))
    (t : L.FiniteClassTree21 endpoint K X) : L.Hull K X := by
  induction t with
  | seed => exact .base
  | retract r _ ih => exact .summand (n:=r.degree) ⟨r.inc,r.proj,r.equation⟩ ih
  | standardCone c _ _ hx hy =>
    obtain ⟨T,_,hT⟩ := h c
    exact .cone ⟨T,hT⟩ hx hy

#print axioms FiniteClassRetract21
#print axioms FiniteClassTree21
#print axioms finiteClassTree_nonempty_seed21
#print axioms finiteClassTree_ofGrSplit21
#print axioms finiteClassTree_ofStandardCone21
#print axioms finiteClassTree_ofMatchedCone21
#print axioms finiteClassTree_toHull21
end HigherReconstruction.PointRecovery.Morita.Table
end
