import HigherReconstruction.PeifferNodeLocal
import HigherReconstruction.PeifferNodeAlternating

/-! # The reduced fixed line in invariant coordinates -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Reflection
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (r : Reflection k S)
variable [NeZero (2:k)]

def axis : r.base →ₐ[k] O k := r.eval.comp r.base.val

theorem axis_onto : Function.Surjective r.axis := Auslander.line_lifts r

theorem axis_element (x : r.base) (h : r.axis x=0) :
    ∃ l m : r.anti, r.byAnti r.A l + r.byAnti r.B m = x := by
  obtain ⟨y,z,hx⟩ := r.kernel x.val h
  have g := r.fixed x
  rw [hx,map_add,map_mul,map_mul,r.neg_a,r.neg_b,neg_mul,neg_mul] at g
  refine ⟨r.minus y,r.minus z,Subtype.ext ?_⟩
  change r.a*(half k S*(y-r.σ y))+r.b*(half k S*(z-r.σ z))=x.val
  rw [mul_left_comm r.a (half k S),mul_left_comm r.b (half k S),←mul_add,mul_sub,mul_sub]
  have e : r.a*y-r.a*r.σ y+(r.b*z-r.b*r.σ z) =
      (r.a*y+r.b*z)+(-(r.a*r.σ y)+ -(r.b*r.σ z)) := by abel
  rw [e,g,←hx,twice]

theorem byAnti_mem (P : Ideal r.base) (hu : r.u ∈ P) (hw : r.w ∈ P) (hv : r.v ∈ P)
    (x y : r.anti) : r.byAnti r.A x + r.byAnti r.B y ∈ P := by
  obtain ⟨a,b,rfl⟩ := r.generators x
  obtain ⟨c,d,rfl⟩ := r.generators y
  have e : r.byAnti r.B r.A = r.w := Subtype.ext (mul_comm r.b r.a)
  simp only [map_add,map_smul,e]
  exact P.add_mem (P.add_mem (P.smul_mem a hu) (P.smul_mem b hw))
    (P.add_mem (P.smul_mem c hw) (P.smul_mem d hv))

theorem in_locus (P : Ideal r.base) (p : P.IsPrime) :
    P ∈ r.singular ↔ RingHom.ker r.axis ≤ P := by
  constructor
  · rintro ⟨hu,hv⟩
    have hw : r.w ∈ P := p.mem_of_pow_mem 2 (by
      rw [pow_two,←r.relation]
      exact P.mul_mem_left _ hv)
    intro x hx
    obtain ⟨l,m,rfl⟩ := r.axis_element x hx
    exact r.byAnti_mem P hu hw hv l m
  · intro h
    have ha : r.eval r.a = 0 := r.restrict_anti r.A
    have hb : r.eval r.b = 0 := r.restrict_anti r.B
    constructor
    · apply h
      change r.eval (r.a*r.a) = 0
      rw [map_mul,ha,mul_zero]
    · apply h
      change r.eval (r.b*r.b) = 0
      rw [map_mul,hb,mul_zero]

#print axioms axis_onto
#print axioms in_locus
end HigherReconstruction.ResidueDual.Node.Reflection

