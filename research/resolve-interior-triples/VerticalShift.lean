import GraphPatch

namespace ConwayThrackle

open Set
open scoped Topology

def shiftArc (arc : ℝ → P30) (parameterCutoff shift : ℝ → ℝ) (t : ℝ) : P30 :=
  ((arc t).1, (arc t).2 + parameterCutoff t * shift (arc t).1)

theorem shiftArc_smooth {arc : ℝ → P30} {parameterCutoff shift : ℝ → ℝ}
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) arc)
    (hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) parameterCutoff)
    (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) shift) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shiftArc arc parameterCutoff shift) :=
  ha.fst.prodMk (ha.snd.add (hp.mul (hs.comp ha.fst)))

theorem shiftArc_horizontalDerivative {arc : ℝ → P30} {parameterCutoff shift : ℝ → ℝ}
    {t : ℝ} (ha : DifferentiableAt ℝ arc t)
    (hs : DifferentiableAt ℝ (shiftArc arc parameterCutoff shift) t) :
    (deriv (shiftArc arc parameterCutoff shift) t).1 = (deriv arc t).1 := by
  have hOld := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ha.hasDerivAt
  have hNew := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hs.hasDerivAt
  exact hNew.deriv.symm.trans hOld.deriv

theorem shiftArc_unchanged_jet {arc : ℝ → P30} {parameterCutoff shift : ℝ → ℝ} {t : ℝ}
    (unchanged : ∀ᶠ u in 𝓝 t, parameterCutoff u * shift (arc u).1 = 0) :
    shiftArc arc parameterCutoff shift t = arc t ∧
      deriv (shiftArc arc parameterCutoff shift) t = deriv arc t := by
  have he : shiftArc arc parameterCutoff shift =ᶠ[𝓝 t] arc := by
    filter_upwards [unchanged] with u hu
    simp [shiftArc, hu]
  exact ⟨he.eq_of_nhds, he.deriv_eq⟩

theorem shiftArc_graph {arc : ℝ → P30} {g parameterCutoff shift : ℝ → ℝ} {t : ℝ}
    (oldGraph : (fun u => (arc u).2) =ᶠ[𝓝 t] fun u => g (arc u).1)
    (ones : parameterCutoff =ᶠ[𝓝 t] 1) :
    (fun u => (shiftArc arc parameterCutoff shift u).2) =ᶠ[𝓝 t]
      fun u => (g + shift) (shiftArc arc parameterCutoff shift u).1 := by
  filter_upwards [oldGraph, ones] with u hg hp
  change (arc u).2 + parameterCutoff u * shift (arc u).1 =
    g (arc u).1 + shift (arc u).1
  change parameterCutoff u = 1 at hp
  rw [hg, hp, one_mul]

/-- Support in an interior vertical band preserves rectangle membership
when the displacement is smaller than the remaining vertical margin. -/
theorem shiftArc_region_membership {arc : ℝ → P30}
    {parameterCutoff shift : ℝ → ℝ} {U : Set ℝ} {a b ε t : ℝ}
    (support : parameterCutoff t * shift (arc t).1 ≠ 0 →
      (arc t).2 ∈ Icc (a + ε) (b - ε))
    (small : |parameterCutoff t * shift (arc t).1| < ε) :
    arc t ∈ U ×ˢ Ioo a b ↔ shiftArc arc parameterCutoff shift t ∈ U ×ˢ Ioo a b := by
  by_cases h : parameterCutoff t * shift (arc t).1 = 0
  · simp [shiftArc, h]
  have hb := support h
  have hs := abs_lt.mp small
  have hε : 0 < ε := (abs_nonneg _).trans_lt small
  change ((arc t).1 ∈ U ∧ a < (arc t).2 ∧ (arc t).2 < b) ↔
    ((arc t).1 ∈ U ∧ a < (arc t).2 + parameterCutoff t * shift (arc t).1 ∧
      (arc t).2 + parameterCutoff t * shift (arc t).1 < b)
  constructor
  · intro hp
    exact ⟨hp.1, by linarith [hb.1,hs.1], by linarith [hb.2,hs.2]⟩
  · intro hp
    exact ⟨hp.1, (lt_add_of_pos_right a hε).trans_le hb.1,
      hb.2.trans_lt (sub_lt_self b hε)⟩

theorem shiftArc_preserves_chart {arc : ℝ → P30}
    {g parameterCutoff shift : ℝ → ℝ} {region : Set P30} {U : Set ℝ}
    (old : ArcGraphOn arc g region U)
    (membership : ∀ t ∈ Icc (0:ℝ) 1, arc t ∈ region ↔
      shiftArc arc parameterCutoff shift t ∈ region)
    (ones : ∀ t ∈ Icc (0:ℝ) 1, arc t ∈ region → parameterCutoff t = 1) :
    ArcGraphOn (shiftArc arc parameterCutoff shift) (g + shift) region U := by
  have domain : {t | t ∈ Icc (0:ℝ) 1 ∧ shiftArc arc parameterCutoff shift t ∈ region} =
      {t | t ∈ Icc (0:ℝ) 1 ∧ arc t ∈ region} := by
    ext t
    change (t ∈ Icc (0:ℝ) 1 ∧ shiftArc arc parameterCutoff shift t ∈ region) ↔
      (t ∈ Icc (0:ℝ) 1 ∧ arc t ∈ region)
    exact and_congr_right fun ht => (membership t ht).symm
  refine ⟨?_, ?_⟩
  · change BijOn (fun t => (arc t).1)
      {t | t ∈ Icc (0:ℝ) 1 ∧ shiftArc arc parameterCutoff shift t ∈ region} U
    rw [domain]
    exact old.1
  · intro t ht h
    have hOld := (membership t ht).mpr h
    change (arc t).2 + parameterCutoff t * shift (arc t).1 = g (arc t).1 + shift (arc t).1
    rw [old.2 t ht hOld, ones t ht hOld, one_mul]

/-- A cutoff can be one on a smaller parameter neighborhood while its closed
support remains inside the given graph chart and vertical safety band. -/
theorem parameterCutoff_inside_neighborhood {W : Set ℝ} {t : ℝ} (hW : W ∈ 𝓝 t) :
    ∃ χ : ContDiffBump t, Metric.closedBall t χ.rOut ⊆ W ∧
      (∀ u ∈ Metric.ball t χ.rIn, χ =ᶠ[𝓝 u] 1) ∧
      (∀ u ∉ W, χ =ᶠ[𝓝 u] 0) := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  let χ : ContDiffBump t := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsub : Metric.closedBall t χ.rOut ⊆ W := by
    intro u hu
    apply hrW
    have hle := Metric.mem_closedBall.mp hu
    change dist u t ≤ r / 2 at hle
    exact Metric.mem_ball.mpr (by linarith)
  refine ⟨χ, hsub, fun u hu => χ.eventuallyEq_one_of_mem_ball hu, ?_⟩
  intro u hu
  have hout : u ∈ (Metric.closedBall t χ.rOut)ᶜ := fun hm => hu (hsub hm)
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hout] with v hv
  exact χ.zero_of_le_dist (le_of_not_ge fun h => hv (Metric.mem_closedBall.mpr h))

theorem shiftArc_unchanged_outside_rectangle {arc : ℝ → P30}
    {parameterCutoff shift : ℝ → ℝ} {a b center r t : ℝ}
    (hr : 0 < r) (hc : ContinuousAt arc t)
    (hcut : (arc t).2 ∉ Ioo a b → parameterCutoff =ᶠ[𝓝 t] 0)
    (hshift : ∀ x, 3 * r / 4 ≤ |x - center| → shift x = 0)
    (hout : arc t ∉ Icc (center - r) (center + r) ×ˢ Ioo a b) :
    shiftArc arc parameterCutoff shift t = arc t ∧
      deriv (shiftArc arc parameterCutoff shift) t = deriv arc t := by
  apply shiftArc_unchanged_jet
  by_cases hy : (arc t).2 ∈ Ioo a b
  · have hx : (arc t).1 ∉ Icc (center - r) (center + r) := fun h => hout ⟨h,hy⟩
    have hrx : r < |(arc t).1 - center| := by
      by_contra! h
      obtain ⟨hl,hu⟩ := abs_le.mp h
      exact hx ⟨by linarith, by linarith⟩
    have hpos : 3 * r / 4 < |(arc t).1 - center| := by linarith
    have hn := ((hc.fst.sub continuousAt_const).abs).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (show |(arc t).1 - center| ∈ Ioi (3*r/4) from hpos))
    filter_upwards [hn] with u hu
    have hu' : 3*r/4 < |(arc u).1 - center| := hu
    rw [hshift _ hu'.le, mul_zero]
  · filter_upwards [hcut hy] with u hu
    change parameterCutoff u = 0 at hu
    rw [hu, zero_mul]

theorem chart_verticalShift_is_localReplacement {n m : ℕ}
    {p : Fin n → P30} {c : Fin m → ℝ → P30}
    (active : Set (Fin m)) (g χ shift : Fin m → ℝ → ℝ)
    {a b center r ε : ℝ} (hr : 0 < r)
    (vertices : ∀ v, p v ∉ Icc (center-r) (center+r) ×ˢ Ioo a b)
    (smooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (c i))
    (cutoffSmooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i))
    (shiftSmooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shift i))
    (small : ∀ i t, |χ i t * shift i (c i t).1| < ε)
    (support : ∀ i t, χ i t * shift i (c i t).1 ≠ 0 → (c i t).2 ∈ Icc (a+ε) (b-ε))
    (cutoffZero : ∀ i t, (c i t).2 ∉ Ioo a b → χ i =ᶠ[𝓝 t] 0)
    (shiftZero : ∀ i x, 3*r/4 ≤ |x-center| → shift i x = 0)
    (activeOfHit : ∀ i t, t ∈ Icc (0:ℝ) 1 →
      c i t ∈ Icc (center-r) (center+r) ×ˢ Ioo a b → i ∈ active)
    (chart : ∀ i ∈ active, ArcGraphOn (c i) (g i)
      (Icc (center-r) (center+r) ×ˢ Ioo a b) (Icc (center-r) (center+r)))
    (horizontal : ∀ i t, t ∈ Icc (0:ℝ) 1 →
      c i t ∈ Icc (center-r) (center+r) ×ˢ Ioo a b → (deriv (c i) t).1 ≠ 0)
    (oldPairs : ∀ i j, i ≠ j → ∀ z, ArcMeeting c i j z →
      (c i z.1 ∈ Icc (center-r) (center+r) ×ˢ Ioo a b ↔ i ∈ active ∧ j ∈ active))
    (roots : ∀ i ∈ active, ∀ j ∈ active, i ≠ j →
      ∃! x, x ∈ Icc (center-r) (center+r) ∧ (g i + shift i) x = (g j + shift j) x)
    (slopes : ∀ i ∈ active, ∀ j ∈ active, i ≠ j →
      ∀ x ∈ Icc (center-r) (center+r), (g i + shift i) x = (g j + shift j) x →
      deriv (g i + shift i) x ≠ deriv (g j + shift j) x)
    (graphAt : ∀ i t, t ∈ Icc (0:ℝ) 1 →
      c i t ∈ Icc (center-r) (center+r) ×ˢ Ioo a b →
      DifferentiableAt ℝ (g i) (c i t).1 ∧
      ((fun u => (c i u).2) =ᶠ[𝓝 t] fun u => g i (c i u).1) ∧ χ i =ᶠ[𝓝 t] 1) :
    LocalReplacement p c (fun i => shiftArc (c i) (χ i) (shift i))
      (Icc (center-r) (center+r) ×ˢ Ioo a b) := by
  let U := Icc (center-r) (center+r)
  let region := U ×ˢ Ioo a b
  let d (i : Fin m) := shiftArc (c i) (χ i) (shift i)
  have hsmooth (i : Fin m) := shiftArc_smooth (smooth i) (cutoffSmooth i) (shiftSmooth i)
  have hmem (i : Fin m) (t : ℝ) : c i t ∈ region ↔ d i t ∈ region :=
    shiftArc_region_membership (support i t) (small i t)
  refine localReplacement_of_graphs active (fun i => g i + shift i) vertices hsmooth
    (fun i t _ => hmem i t) ?_ ?_ ?_ ?_ oldPairs roots slopes ?_
  · intro i t _ ht
    exact shiftArc_unchanged_outside_rectangle hr (smooth i).continuous.continuousAt
      (cutoffZero i t) (shiftZero i) ht
  · intro i t ht hin
    exact activeOfHit i t ht ((hmem i t).mpr hin)
  · intro i hi
    refine shiftArc_preserves_chart (chart i hi) (fun t _ => hmem i t) ?_
    intro t ht hin
    exact (graphAt i t ht hin).2.2.eq_of_nhds
  · intro i t ht hin
    rw [shiftArc_horizontalDerivative ((smooth i).differentiable (by simp) t)
      ((hsmooth i).differentiable (by simp) t)]
    exact horizontal i t ht ((hmem i t).mpr hin)
  · intro i t ht hin
    obtain ⟨hdiff,hgraph,hones⟩ := graphAt i t ht ((hmem i t).mpr hin)
    exact ⟨hdiff.add ((shiftSmooth i).differentiable (by simp) _),
      shiftArc_graph hgraph hones⟩

end ConwayThrackle
