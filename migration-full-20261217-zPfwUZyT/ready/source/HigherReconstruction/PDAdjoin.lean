import HigherReconstruction.PDMult

/-!
# The induced h-map and its comparison theorem

The only data are one multiplication and idempotent per complex
and a continuous multiplicative vertex-preserving quasi-isomorphism
in weak dual coordinates. There are no auxiliary face, finiteness,
homotopy-inverse, or convergence hypotheses.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

variable {X Y T : Type u}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

variable {D : Discrete k X} {E : Discrete k Y} {L : Discrete k T}

namespace Pointed
variable (D : Pointed A) (E : Pointed B) (F : Arrow A B)

theorem comm_d : (Slot.all A).Commutes F (Slot.all B) := fun _ => rfl

theorem comm_l (h : D.Hom E F) : D.l.Commutes F E.l := by
  intro x;rw [D.project_l,E.project_l,h.vertex,h.mult]

theorem comm_m (h : D.Hom E F) : D.m.Commutes F E.m := by
  intro x;rw [D.project_m,E.project_m,h.vertex,h.mult,h.mult]

theorem comm_r (h : D.Hom E F) : D.r.Commutes F E.r := by
  intro x;rw [D.project_r,E.project_r,h.vertex,h.mult]

theorem preserves (h : D.Hom E F) :
    D.cuts.Preserves E.cuts (D.corners.map E.corners F) := by
  have hd := comm_d F
  have hl := D.comm_l E F h
  have hm := D.comm_m E F h
  have hr := D.comm_r E F h
  exact ⟨(Slot.all A).split_natural D.l D.r D.p F (Slot.all B) E.l E.r E.p h.mult
      hd hl hr D.stable_d E.stable_d,
    D.l.split_natural D.l D.m D.p F E.l E.l E.m E.p h.mult
      hl hl hm D.stable_l E.stable_l,
    D.m.split_natural D.m D.m D.p F E.m E.m E.m E.p h.mult
      hm hm hm D.stable_m E.stable_m,
    D.r.split_natural D.m D.r D.p F E.r E.m E.r E.p h.mult
      hr hm hr D.stable_r E.stable_r⟩

abbrev bar := D.cuts.faces.total

def barMap (h : D.Hom E F) : Chain E.bar D.bar :=
  Pieces.Map.chain (D.preserves E F h).natural

theorem barMap_word (h : D.Hom E F) (x : E.corners.pieces.Total) (q : ℕ) :
    (D.barMap E F h).f x q = ((D.corners.map E.corners F).word q).pc.f (x q) := rfl

theorem barMap_zero (h : D.Hom E F) (x : E.corners.pieces.Total) :
    (D.barMap E F h).f x 0 = F.pc.f (x 0) := rfl

theorem h_quasi (h : D.Hom E F) (hq : QuasiIso F.pc) : QuasiIso (D.barMap E F h) :=
  (D.preserves E F h).quasi (D.corners.map_good E.corners F (D.projections E F h) hq)

theorem stop (n : ℤ) (x : D.corners.pieces.Total) (hx : x ∈ D.bar.C n)
    (q : ℕ) (hq : (-n).toNat < q) : x q = 0 := D.corners.pieces.stop n q hq (hx q)

theorem continuous_h_quasi
    (T : Chain B.pc A.pc) (hc : @Continuous _ _ (weak k W) (weak k V) T.f)
    (hm : ∀ x y, D.mul (T.f x) (T.f y) = T.f (E.mul x y))
    (he : D.e = T.f E.e) (hq : QuasiIso T) :
    ∃ (s : Arrow A B) (h : D.Hom E s), s.pc = T ∧ QuasiIso (D.barMap E s h) := by
  obtain ⟨s,rfl⟩ := discrete_of_continuous T hc
  let h : D.Hom E s := ⟨hm,he⟩
  exact ⟨s,h,rfl,D.h_quasi E s h hq⟩

#print axioms h_quasi
#print axioms continuous_h_quasi
#print axioms stop
end Pointed
end HigherReconstruction.PCDual

