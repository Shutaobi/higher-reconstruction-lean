import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalDiff31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-!
The genuine cycle/boundary construction gives H directly when the
actual target Hom universe differs from the native Word universe.
Unlike the project's bundled Chain, the restrictions/quotient maps
are allowed to have differently sized domain and codomain. The objects
and Hom carriers are unchanged, so the original table can be used
without replacing its marks by labels in a new model.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory
open PointRecovery.Morita (Table)
open DiagonalClasses (cycles cls exacts)
open DiagonalEnriched (boundaries boundary_at)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)
variable (hZero : WordTargetZeroComm31 k K G) (hId : WordTargetIdLaw31 k K G)
variable (hMul : WordTargetZeroMul31 k K G) (hE : WordTargetEpsDiff31 k K G)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

local notation "W₀" => nativeWordTable31 k K

def wordTargetCycles31 (A B : BoundedCoh R) (p : ℤ) :
    cycles ((W₀).hom A B) p →ₗ[k] cycles (T.hom (obj A) (obj B)) p :=
  ((wordTargetEval31 k K G A B p).comp (cycles ((W₀).hom A B) p).subtype).codRestrict
    (cycles (T.hom (obj A) (obj B)) p) (by
      intro x
      change (T.hom (obj A) (obj B)).d p (wordTargetEval31 k K G A B p x.val) = 0
      have hx : wordD31 k K p x.val = 0 := x.property
      rw [wordTargetEval_d31 k K G hZero hId hMul hE, hx, map_zero])

theorem wordTargetCycles_exact31 (A B : BoundedCoh R) (p : ℤ)
    (x : cycles ((W₀).hom A B) p) (hx : x ∈ exacts ((W₀).hom A B) p) :
    wordTargetCycles31 k K G hZero hId hMul hE A B p x ∈ exacts (T.hom (obj A) (obj B)) p := by
  obtain ⟨q,rfl⟩ : ∃ q : ℤ, p=q+1 := ⟨p-1,by omega⟩
  have hx' : x.val ∈ boundaries ((W₀).hom A B) (q+1) := hx
  obtain ⟨z,hz⟩ := (boundary_at (D:=(W₀).hom A B) (n:=q) x.val).mp hx'
  have hd := wordTargetEval_d31 k K G hZero hId hMul hE q z
  refine (boundary_at (D:=T.hom (obj A) (obj B)) (n:=q) _).mpr
    ⟨wordTargetEval31 k K G A B q z, ?_⟩
  exact hd.trans (congrArg (wordTargetEval31 k K G A B (q+1)) hz)

def wordTargetH31 (A B : BoundedCoh R) (p : ℤ) :
    (W₀).Hom A B p →ₗ[k] T.Hom (obj A) (obj B) p :=
  (exacts ((W₀).hom A B) p).mapQ (exacts (T.hom (obj A) (obj B)) p)
    (wordTargetCycles31 k K G hZero hId hMul hE A B p)
    (fun x hx => wordTargetCycles_exact31 k K G hZero hId hMul hE A B p x hx)

theorem wordTargetH_cls31 (A B : BoundedCoh R) (p : ℤ) (x : cycles ((W₀).hom A B) p) :
    wordTargetH31 k K G hZero hId hMul hE A B p (cls ((W₀).hom A B) p x) =
      cls (T.hom (obj A) (obj B)) p (wordTargetCycles31 k K G hZero hId hMul hE A B p x) :=
  rfl

theorem wordTargetH_comp31 {A B C : BoundedCoh R} {p q n : ℤ} (e : p+q=n)
    (y : (W₀).Hom B C p) (x : (W₀).Hom A B q) :
    wordTargetH31 k K G hZero hId hMul hE A C n ((W₀).comp e y x) =
      T.comp e (wordTargetH31 k K G hZero hId hMul hE B C p y)
        (wordTargetH31 k K G hZero hId hMul hE A B q x) := by
  obtain ⟨y,rfl⟩ := (exacts ((W₀).hom B C) p).mkQ_surjective y
  obtain ⟨x,rfl⟩ := (exacts ((W₀).hom A B) q).mkQ_surjective x
  rw [Table.comp_cls, wordTargetH_cls31, wordTargetH_cls31, wordTargetH_cls31, Table.comp_cls]
  exact congrArg (cls (T.hom (obj A) (obj C)) n)
    (Subtype.ext (wordTargetEval_m31 k K G hMul hId e y.val x.val))

theorem wordTargetH_id31 (A : BoundedCoh R) :
    wordTargetH31 k K G hZero hId hMul hE A A 0 ((W₀).ident A) = T.ident (obj A) := by
  unfold Table.ident
  rw [wordTargetH_cls31]
  exact congrArg (cls (T.hom (obj A) (obj A)) 0)
    (Subtype.ext ((wordTargetEval31_zeroWord k K G A A 0 (idHom A)).trans (hId A)))

def wordTargetHZeroFunctor31 :
    Table.OriginalHZeroObj31 W₀ ⥤ Table.OriginalHZeroObj31 T where
  obj A := ⟨obj A.val⟩
  map {A B} f := wordTargetH31 k K G hZero hId hMul hE A.val B.val 0 f
  map_id A := wordTargetH_id31 k K G hZero hId hMul hE A.val
  map_comp {A B C} f g :=
    wordTargetH_comp31 k K G hZero hId hMul hE (A:=A.val) (B:=B.val) (C:=C.val)
      (zero_add (0:ℤ)) g f

#print axioms wordTargetCycles_exact31
#print axioms wordTargetH_cls31
#print axioms wordTargetH_comp31
#print axioms wordTargetH_id31
#print axioms wordTargetHZeroFunctor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
