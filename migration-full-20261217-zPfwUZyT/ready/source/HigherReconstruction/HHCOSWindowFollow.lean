import HigherReconstruction.HHCOSWindowThree
import HigherReconstruction.HHCOSFollow

/-! # A specified first-window dg zigzag lifts with BOTH cohomology maps preserved -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.HHBarMap
universe u
variable {k R S Q Q' J J' : Type u} [Field k]
  [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' S}
  {P : DGSide U Q} {P' : DGSide U' Q'} {X Y : AlgebraDG k}

open HigherReconstruction.HHArityCone Rebase
namespace Tagged
variable {label : H X 0 → R} {label' : H Y 0 → S}
  (p : Tagged (X:=X) P label) (p' : Tagged (X:=Y) P' label')
  (φ : R ≃ₐ[k] S)
  {read : H (X.window (-1)) 0 → R} {read' : H (Y.window (-1)) 0 → S}
  (comm : ∀ z, read (X.windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl z) = label z)
  (comm' : ∀ z, read' (Y.windowEquiv (by decide : (-1:ℤ) ≤ 0) le_rfl z) = label' z)
  (a : ThreeData P) (b : ThreeData P')
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  (cos : HasEnvelope a.M a.m)


variable (f : Zigzag (X.window (-1)) (Y.window (-1)))

def toCut : Zigzag (truncated P (-1)) (truncated P' (-1)) :=
  move (endpoint P (-1)) (endpoint P' (-1))
    (pull (p.edge.window (-1)) (p'.edge.window (-1)) f)

include comm comm' in
theorem toCut_reads (hf : ∀ z, read' (f.equiv 0 z) = φ (read z)) :
    Reads φ (by decide : (-1:ℤ) ≤ 0) (p.toCut p' f) :=
  move_zero (endpoint P (-1)) (endpoint P' (-1)) (r:=firstZero P) (s:=firstZero P')
    (r':=projectTrunc P (by decide : (-1:ℤ) ≤ 0))
    (s':=projectTrunc P' (by decide : (-1:ℤ) ≤ 0))
    φ AlgEquiv.refl AlgEquiv.refl (firstZero_endpoint P) (firstZero_endpoint P') _
    (pull_zero (p.edge.window (-1)) (p'.edge.window (-1))
      (r:=firstZero P) (s:=firstZero P') (r':=read) (s':=read')
      φ AlgEquiv.refl AlgEquiv.refl (p.firstZero_square comm) (p'.firstZero_square comm') f hf)

theorem toCut_maps (q : Zigzag (side P) (side P'))
    (agree : ∀ i, (q.cut (-1)).equiv i = (p.toCut p' f).equiv i)
    (i : ℤ) (l : -1 ≤ i) (u : i ≤ 0) (x : H X i) :
    f.equiv i (X.windowEquiv l u x) =
      Y.windowEquiv l u ((move p.edge p'.edge q).equiv i x) := by
  obtain ⟨z,rfl⟩ := (p.edge.equiv i).surjective x
  have e := congrArg (fun E => E ((P.cutArrow (-1)).onH i z)) (agree i)
  change (q.cut (-1)).equiv i ((P.cutArrow (-1)).onH i z) =
    (p.toCut p' f).equiv i ((P.cutArrow (-1)).onH i z) at e
  rw [q.cut_H l u,← endpoint_natural P l u,← endpoint_natural P' l u,toCut,move_eval] at e
  have c := ((endpoint P' (-1)).equiv i).injective e
  rw [move_eval,← p.edge.window_natural l u,← p'.edge.window_natural l u,c,pull_eval]

include p p' comm comm' a b roots residue cos in
theorem follows (hf : ∀ z, read' (f.equiv 0 z) = φ (read z)) :
    ∃ q : Zigzag X Y, (∀ z, label' (q.equiv 0 z) = φ (label z)) ∧
      ∀ (i : ℤ) (l : -1 ≤ i) (u : i ≤ 0) (x : H X i),
        f.equiv i (X.windowEquiv l u x) = Y.windowEquiv l u (q.equiv i x) := by
  have e := (follows_first φ a.t b.t a.qi b.qi a.m b.m a.coords b.coords a.fg b.fg
    roots Z residue a.above b.above cos a.delta b.delta (p.toCut p' f)).mpr
      (p.toCut_reads p' φ comm comm' f hf)
  obtain ⟨s,ag⟩ := e
  refine ⟨move p.edge p'.edge s.zigzag,?_,p.toCut_maps p' f s.zigzag ag⟩
  exact move_zero p.edge p'.edge (r:=project P) (s:=project P') (r':=label) (s':=label')
    φ AlgEquiv.refl AlgEquiv.refl p.atZero p'.atZero s.zigzag s.zigzag_commutes

#print axioms toCut_maps
#print axioms follows
end Tagged
end HigherReconstruction.HHPrimitive.COS

