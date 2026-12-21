import Target
import Mathlib

namespace ConwayThrackle

open Set

noncomputable def shear (s : ℝ) : P30 →L[ℝ] P30 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem shear_apply (s : ℝ) (v : P30) : shear s v = (v.1 + s * v.2, v.2) := rfl

theorem shear_injective (s : ℝ) : Function.Injective (shear s) := by
  intro v w he
  have hy : (shear s v).2 = (shear s w).2 := congrArg Prod.snd he
  have hx : v.1 + s * v.2 = w.1 + s * w.2 := congrArg Prod.fst he
  exact Prod.ext (add_right_cancel (hy ▸ hx)) hy

private theorem deriv_shear (s : ℝ) {f : ℝ → P30} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) :
    deriv (shear s ∘ f) t = shear s (deriv f t) :=
  ((shear s).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv

theorem drawing_shear {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
    {c : Fin m → ℝ → P30} (draw : drawing30 p a b c) (s : ℝ) :
    drawing30 (shear s ∘ p) a b (fun i => shear s ∘ c i) := by
  obtain ⟨positions, ordered, edges, arcs, meetings⟩ := draw
  have differentiable (i) (t) : DifferentiableAt ℝ (c i) t :=
    ((arcs i).2.2.1.differentiable (by simp)) t
  have inj := shear_injective s
  refine ⟨inj.comp positions, ordered, edges, ?_, ?_⟩
  · intro i
    obtain ⟨first, last, smooth, simple, regular, misses⟩ := arcs i
    exact ⟨congrArg (shear s) first, congrArg (shear s) last, (shear s).contDiff.comp smooth,
      fun _ hx _ hy h => simple hx hy (inj h),
      fun t ht h => regular t ht (inj ((deriv_shear s (differentiable i t)).symm.trans
        (h.trans (map_zero (shear s)).symm))),
      fun t ht v h => misses t ht v (inj h)⟩
  · intro i j ne
    obtain ⟨meeting, transverse⟩ := meetings i j ne
    constructor
    · obtain ⟨z, hz, uniq⟩ := meeting
      refine ⟨z, ⟨hz.1, hz.2.1, congrArg (shear s) hz.2.2⟩, ?_⟩
      intro w hw
      exact uniq w ⟨hw.1, hw.2.1, inj hw.2.2⟩
    · intro t ht u hu he r scale
      rw [deriv_shear s (differentiable i t), deriv_shear s (differentiable j u),
        ← map_smul] at scale
      exact transverse t ht u hu (inj he) r (inj scale)

/-- One shear separates a finite set of points in its first coordinate and
makes the first coordinate of every indicated nonzero vector nonzero. -/
theorem exists_shear_for_finite_sets {points vectors : Set P30}
    (finitePoints : points.Finite) (finiteVectors : vectors.Finite) :
    ∃ s : ℝ, Set.InjOn (fun v => (shear s v).1) points ∧
      ∀ v ∈ vectors, v ≠ 0 → (shear s v).1 ≠ 0 := by
  let differences := (fun vw : P30 × P30 => vw.1 - vw.2) '' (points ×ˢ points)
  let forbidden := (fun v : P30 => -v.1 / v.2) '' (vectors ∪ differences)
  have finiteDiff : differences.Finite := (finitePoints.prod finitePoints).image _
  have finiteForbidden : forbidden.Finite := (finiteVectors.union finiteDiff).image _
  obtain ⟨s, hs⟩ := finiteForbidden.exists_notMem
  have avoids (v : P30) (hv : v ∈ vectors ∪ differences) (ne : v ≠ 0) :
      (shear s v).1 ≠ 0 := by
    intro zero
    change v.1 + s * v.2 = 0 at zero
    by_cases second : v.2 = 0
    · simp [second] at zero
      exact ne (Prod.ext zero second)
    · have eq : s = -v.1 / v.2 := (eq_div_iff second).mpr (by linarith)
      exact hs (eq ▸ Set.mem_image_of_mem (fun w : P30 => -w.1 / w.2) hv)
  refine ⟨s, ?_, fun v hv => avoids v (Or.inl hv)⟩
  intro v hv w hw eq
  by_contra ne
  have hDiff : v - w ∈ differences := ⟨(v,w), ⟨hv, hw⟩, rfl⟩
  apply avoids (v - w) (Or.inr hDiff) (sub_ne_zero.mpr ne)
  rw [map_sub]
  exact sub_eq_zero.mpr eq

/-- The vertices and all meeting locations of a frozen drawing. -/
def eventPoints {n m : ℕ} (p : Fin n → P30) (c : Fin m → ℝ → P30) : Set P30 :=
  Set.range p ∪ {q | ∃ (i j : Fin m) (t u : ℝ), i ≠ j ∧
    t ∈ Icc 0 1 ∧ u ∈ Icc 0 1 ∧ c i t = q ∧ c j u = q}

/-- One global shear makes all distinct event locations have distinct first
coordinates and all first-coordinate velocities nonzero at pairwise meetings. -/
theorem drawing_exists_generic_shear {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
    {c : Fin m → ℝ → P30} (draw : drawing30 p a b c) :
    ∃ s : ℝ, drawing30 (shear s ∘ p) a b (fun i => shear s ∘ c i) ∧
      Set.InjOn (fun v => (shear s v).1) (eventPoints p c) ∧
      ∀ i j : Fin m, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        c i t = c j u → (deriv (shear s ∘ c i) t).1 ≠ 0 := by
  classical
  let mark (i j : Fin m) : ℝ × ℝ :=
    if ne : i ≠ j then Classical.choose (draw.2.2.2.2 i j ne).1 else (0,0)
  have mark_eq {i j : Fin m} (ne : i ≠ j) {t u : ℝ}
      (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (eq : c i t = c j u) :
      (t,u) = mark i j := by
    rw [show mark i j = Classical.choose (draw.2.2.2.2 i j ne).1 by simp [mark, ne]]
    exact (Classical.choose_spec (draw.2.2.2.2 i j ne).1).2 _ ⟨ht, hu, eq⟩
  let positions (ij : Fin m × Fin m) := c ij.1 (mark ij.1 ij.2).1
  let tangents (ij : Fin m × Fin m) := deriv (c ij.1) (mark ij.1 ij.2).1
  have finitePoints : (eventPoints p c).Finite := by
    apply ((finite_range p).union (finite_range positions)).subset
    rintro q (vertex | ⟨i, j, t, u, ne, ht, hu, hi, hj⟩)
    · exact Or.inl vertex
    · have tEq := congrArg Prod.fst (mark_eq ne ht hu (hi.trans hj.symm))
      exact Or.inr ⟨(i,j), (congrArg (c i) tEq).symm.trans hi⟩
  obtain ⟨s, injectiveEvents, avoids⟩ :=
    exists_shear_for_finite_sets finitePoints (finite_range tangents)
  refine ⟨s, drawing_shear draw s, injectiveEvents, ?_⟩
  intro i j ne t ht u hu eq
  have tEq := congrArg Prod.fst (mark_eq ne ht hu eq)
  obtain ⟨_, _, smooth, _, regular, _⟩ := draw.2.2.2.1 i
  rw [deriv_shear s (smooth.differentiable (by simp) t)]
  exact avoids (deriv (c i) t)
    ⟨(i,j), (congrArg (deriv (c i)) tEq).symm⟩ (regular t ht)

open scoped Topology

/-- A local graph chart and its inverse in the arc parameter. -/
theorem local_smooth_graph_with_inverse {f : ℝ → P30} {t : ℝ}
    (smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (nonvertical : (deriv f t).1 ≠ 0) :
    ∃ g inverse : ℝ → ℝ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (f t).1 ∧
      g (f t).1 = (f t).2 ∧
      (∀ᶠ u in 𝓝 t, g (f u).1 = (f u).2) ∧
      HasDerivAt g ((deriv f t).2 / (deriv f t).1) (f t).1 ∧
      ContinuousAt inverse (f t).1 ∧ inverse (f t).1 = t ∧
      (∀ᶠ u in 𝓝 t, inverse (f u).1 = u) ∧
      (∀ᶠ x in 𝓝 (f t).1, (f (inverse x)).1 = x) := by
  let X : ℝ → ℝ := Prod.fst ∘ f
  let Y : ℝ → ℝ := Prod.snd ∘ f
  let top : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)
  have smoothX : ContDiffAt ℝ top X t := smooth.contDiffAt.fst
  have smoothY : ContDiffAt ℝ top Y t := smooth.contDiffAt.snd
  have derivF := (smooth.differentiable (by simp) t).hasDerivAt
  have derivX : HasDerivAt X (deriv f t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t derivF
  have derivY : HasDerivAt Y (deriv f t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t derivF
  have topNe : top ≠ 0 := by simp [top]
  have strictX := smoothX.hasStrictDerivAt' derivX topNe
  let inverse := strictX.localInverse _ _ _ nonvertical
  have inverseAt : inverse (X t) = t := HasStrictFDerivAt.localInverse_apply_image ..
  have inverseSmooth : ContDiffAt ℝ top inverse (X t) :=
    smoothX.to_localInverse (derivX.hasFDerivAt_equiv nonvertical) topNe
  refine ⟨Y ∘ inverse, inverse, ?_, ?_, ?_, ?_, inverseSmooth.continuousAt,
    inverseAt, strictX.eventually_left_inverse nonvertical,
    strictX.eventually_right_inverse nonvertical⟩
  · exact (inverseAt.symm ▸ smoothY).comp (X t) inverseSmooth
  · exact congrArg Y inverseAt
  · exact (strictX.eventually_left_inverse nonvertical).mono (fun u hu => congrArg Y hu)
  · have derivInverse : HasDerivAt inverse ((deriv f t).1)⁻¹ (X t) :=
      (strictX.to_localInverse nonvertical).hasDerivAt
    have derivYAtInverse : HasDerivAt Y (deriv f t).2 (inverse (X t)) := by
      rw [inverseAt]
      exact derivY
    change HasDerivAt (Y ∘ inverse) ((deriv f t).2 / (deriv f t).1) (X t)
    rw [div_eq_mul_inv]
    exact HasDerivAt.comp (𝕜 := ℝ) (𝕜' := ℝ) (X t) derivYAtInverse derivInverse

/-- A smooth plane arc with nonvertical velocity is locally a smooth graph.
Its slope is the vertical velocity divided by the horizontal velocity. -/
theorem local_smooth_graph {f : ℝ → P30} {t : ℝ}
    (smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (nonvertical : (deriv f t).1 ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (f t).1 ∧
      g (f t).1 = (f t).2 ∧
      (∀ᶠ u in 𝓝 t, g (f u).1 = (f u).2) ∧
      HasDerivAt g ((deriv f t).2 / (deriv f t).1) (f t).1 := by
  obtain ⟨g, _, hs, hval, hgraph, hderiv, _⟩ :=
    local_smooth_graph_with_inverse smooth nonvertical
  exact ⟨g, hs, hval, hgraph, hderiv⟩

theorem local_horizontal_chart_for_neighborhood {f : ℝ → P30} {t : ℝ}
    {W : Set ℝ} (hW : W ∈ 𝓝 t)
    (smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (nonvertical : (deriv f t).1 ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (f t).1 ∧
      g (f t).1 = (f t).2 ∧
      HasDerivAt g ((deriv f t).2 / (deriv f t).1) (f t).1 ∧
      ∃ V ∈ 𝓝 t, V ⊆ W ∧
        (∀ u ∈ V, g (f u).1 = (f u).2) ∧
        InjOn (fun u => (f u).1) V ∧
        (∀ Z ∈ 𝓝 t, (fun u => (f u).1) '' Z ∈ 𝓝 (f t).1) := by
  obtain ⟨g, inv, hs, hv, hg, hd, hc, hinv, hleft, hright⟩ :=
    local_smooth_graph_with_inverse smooth nonvertical
  let V := W ∩ {u | g (f u).1 = (f u).2 ∧ inv (f u).1 = u}
  have hV : V ∈ 𝓝 t := Filter.inter_mem hW (hg.and hleft)
  refine ⟨g, hs, hv, hd, V, hV, inter_subset_left, ?_, ?_, ?_⟩
  · exact fun u hu => hu.2.1
  · intro u hu v hvv he
    exact hu.2.2.symm.trans ((congrArg inv he).trans hvv.2.2)
  · intro Z hZ
    have hinvV := hc.preimage_mem_nhds (show Z ∈ 𝓝 (inv (f t).1) from hinv.symm ▸ hZ)
    filter_upwards [hinvV, hright] with x hx hxright
    exact ⟨inv x, hx, hxright⟩

theorem neighborhood_pullback_along_local_chart {f : ℝ → P30} {t : ℝ}
    {V W : Set ℝ} (hV : V ∈ 𝓝 t) (hW : W ∈ 𝓝 t)
    (injective : InjOn (fun u => (f u).1) V)
    (rangeNear : ∀ Z ∈ 𝓝 t, (fun u => (f u).1) '' Z ∈ 𝓝 (f t).1) :
    ∃ R > 0, (∀ x ∈ Icc ((f t).1 - R) ((f t).1 + R),
      ∃ u ∈ V ∩ W, (f u).1 = x) ∧
      ∀ u ∈ V, (f u).1 ∈ Icc ((f t).1 - R) ((f t).1 + R) → u ∈ W := by
  have hn := rangeNear (V ∩ W) (Filter.inter_mem hV hW)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hsmall : Icc ((f t).1 - ε/2) ((f t).1 + ε/2) ⊆ Metric.ball (f t).1 ε := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨ε/2, by positivity, fun x hx => hsub (hsmall hx), ?_⟩
  intro u hu hx
  obtain ⟨v,hv,he⟩ := hsub (hsmall hx)
  change (f v).1 = (f u).1 at he
  exact (injective hv.1 hu he) ▸ hv.2

theorem eventually_horizontal_derivative_ne_zero {f : ℝ → P30} {t : ℝ}
    (smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (nonvertical : (deriv f t).1 ≠ 0) :
    ∀ᶠ u in 𝓝 t, (deriv f u).1 ≠ 0 := by
  have hderiv : Continuous (deriv f) := smooth.continuous_deriv (by simp)
  exact hderiv.fst.continuousAt.preimage_mem_nhds
    (isClosed_singleton.isOpen_compl.mem_nhds nonvertical)

#print axioms drawing_shear
#print axioms exists_shear_for_finite_sets
#print axioms drawing_exists_generic_shear
#print axioms local_smooth_graph
#print axioms local_horizontal_chart_for_neighborhood

end ConwayThrackle
