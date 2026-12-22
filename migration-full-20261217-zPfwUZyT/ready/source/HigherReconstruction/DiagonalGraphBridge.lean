import HigherReconstruction.DiagonalGraphBimodule
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Graph
open Sum
variable {N : Table.{u,v,b} k J} {O : Table.{u,v,c} k K}
    {F : L.Embedding M} {G : N.Embedding O} {A : L.Embedding N} {B : M.Embedding O}
    (h : (F.combine B).Iso (A.combine G))


/-- The mixed part of the map of triangular graphs is not a formal
restriction: an isomorphism of composites acts on the target of
each mixed Hom by postcomposition. -/
def bridge (t : T) (s : S) : Chain (M.hom t (F.obj s)) (O.hom (B.obj t) (G.obj (A.obj s))) :=
  (h.bimodule.f (B.obj t) s).comp (B.arrow.f t (F.obj s))

theorem bridge_bij (qB : ∀ x y n, Function.Bijective (B.push x y n))
    (t : T) (s : S) (n : ℤ) : Function.Bijective ((bridge h t s).app n) := by
  have b : Function.Bijective ((h.bimodule.f (B.obj t) s).app n) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨(h.bimodule.g (B.obj t) s).app n,h.bimodule.gf _ _ _,h.bimodule.fg _ _ _⟩
  exact b.comp (qB t (F.obj s) n)

theorem bridge_left {s s' : S} {t : T} (e : i+j=n)
    (x : (L.hom s s').X i) (z : (M.hom t (F.obj s)).X j) :
    (bridge h t s').app n (M.m e (F.push s s' i x) z) =
      O.m e (G.push (A.obj s) (A.obj s') i (A.push s s' i x)) ((bridge h t s).app j z) := by
  exact (congrArg ((h.bimodule.f (B.obj t) s').app n)
    (map_mul B e (F.push s s' i x) z)).trans
      (h.bimodule.left e x (B.push t (F.obj s) j z))

theorem bridge_right {s : S} {t t' : T} (e : i+j=n)
    (x : (M.hom t' (F.obj s)).X i) (z : (M.hom t t').X j) :
    (bridge h t s).app n (M.m e x z) =
      O.m e ((bridge h t' s).app i x) (B.push t t' j z) := by
  exact (congrArg ((h.bimodule.f (B.obj t) s).app n) (map_mul B e x z)).trans
    (h.bimodule.right e (B.push t' (F.obj s) i x) (B.push t t' j z))

#print axioms bridge_bij
#print axioms bridge_left
#print axioms bridge_right
end Graph
end Table
end HigherReconstruction.PointRecovery.Morita
end
