import HigherReconstruction.HHPrimitiveRoundtrip
import HigherReconstruction.HHPrimitiveResolved
import HigherReconstruction.HHPrimitiveSurject

/-!
# A mutual-lift corollary, independent of the critical exact sequence

Given a lower retraction, Lemma 4.5 supplies the two strict lifts
independently from the respective high bounds. For each y the actual
cycle η(y) − F* j₂* G* j₁* η(y) realizes y modulo precomposition with
F₁. No surjectivity, injectivity, semisimplicity or dimension equality
of either new layer is needed to obtain the modulo statement.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


namespace StageData
variable {C H : Type u} {E : Model k C R} {T : Model k H R}
  (w : Window M T q) (v : Window E N q)
  {f : Arrays k A B} (s : StageData M N.g q N.m f N.u)
  (id0 : M.UnaryOnH0 N f) (F : StrictLifts M.g N.g q M.u M.m N.m f N.u)
  {u : Arrays k C H} (r : StageData E T.g q T.m u T.u)
  (id0' : E.UnaryOnH0 T u) (G : StrictLifts E.g T.g q E.u E.m T.m u T.u)
  (inv : LowerRetract w v (s.arrow id0) (r.arrow id0'))
variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  [Module (Env k R) (Top k N.g q)] [IsScalarTower k (Env k R) (Top k N.g q)]
  [Module (Env k R) X] [IsScalarTower k (Env k R) X]
  (a₁ : SourceActions M q) (a₂ : PulledActions (h := N.g) (q := q) M N.m f)
  (aN : SourceActions N q)

include inv G aN in
theorem mutual_one (y : Top k M.g q →ₗ[Env k R] X) :
    ∃ x : Top k N.g q →ₗ[Env k R] X, y - x.comp (s.layerMap a₁ a₂ F) ∈
      LinearMap.range (evalCycles (X := X) a₁ s.minimal s.deep) := by
  let a := s.lifted id0 F
  let z := extension s.deep y
  let D := actions k R X
  have lower : Below M q (d M D (-q) z) :=
    below_d_of_bimodule a₁ s.minimal s.deep z y (eta_ev s.deep _).symm
  obtain ⟨b,hb,e⟩ := roundtrip w v s id0 F r id0' G inv z lower
  let x := asLayer aN s.unit'.unary_zero s.deep b hb
  refine ⟨x,⟨_,LinearMap.mem_ker.mpr e⟩,LinearMap.ext fun t => ?_⟩
  change evOne (z - pull a.grade a.strict (-q) b) t = _
  rw [evOne_sub,evOne_pull a.grade a.strict,show evOne z = y.restrictScalars k from eta_ev s.deep _]
  rfl

variable {ι : Type u} (V : ι → Type u)
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module (Env k R) (V i)]
  [∀ i, IsScalarTower k (Env k R) (V i)]

include inv G aN in
theorem mutual_all : s.OntoModulo a₁ a₂ F V :=
  fun _ => mutual_one w v s id0 F r id0' G inv a₁ a₂ aN

variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))
  (finite : letI := leftModule k R (Top k N.g q); Module.Finite R (Top k N.g q))
  (eig : EigenInput k)
  {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition E U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (E.d₁_unary U' t'.amap)))
  (bound : ∀ i j, -q < j → Subsingleton (pairExt L i j))
  (bound' : ∀ i j, -q < j → Subsingleton (pairExt L' i j))

variable [Module (Env k R) (Top k T.g q)] [IsScalarTower k (Env k R) (Top k T.g q)]
  (aT : PulledActions (h := T.g) (q := q) E T.m u)
  (finite' : letI := leftModule k R (Top k T.g q); Module.Finite R (Top k T.g q))

include inv aN aT finite finite' hI residue eig qi qi' bound bound' in
theorem mutual_from_Q :
    ∃ (F : StrictLifts M.g N.g q M.u M.m N.m f N.u)
      (G : StrictLifts E.g T.g q E.u E.m T.m u T.u),
      (expand F.val).comp (stage M.g q) = expand F.val ∧
      (expand G.val).comp (stage E.g q) = expand G.val ∧
      s.OntoModulo a₁ a₂ F V := by
  obtain ⟨c,hc,fc,_,_⟩ := s.resolved_lift L a₂ I hI residue finite eig t qi
    (-q) (by omega) bound
  obtain ⟨b,hb,fb,_,_⟩ := r.resolved_lift L' aT I hI residue finite' eig t' qi'
    (-q) (by omega) bound'
  exact ⟨⟨c,hc⟩,⟨b,hb⟩,fc,fb,mutual_all w v s id0 ⟨c,hc⟩ r id0' ⟨b,hb⟩ inv a₁ a₂ aN V⟩

#print axioms mutual_one
#print axioms mutual_all
#print axioms mutual_from_Q
end StageData
end HigherReconstruction.HHPrimitive

