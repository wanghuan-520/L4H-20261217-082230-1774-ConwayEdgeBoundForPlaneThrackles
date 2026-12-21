import VerticalShift
import IsolatingDisk

namespace ConwayThrackle

open Set
open scoped Topology

def AtCrossing {m : ℕ} (c : Fin m → ℝ → P30) (q : P30) (i : Fin m) : Prop :=
  ∃ t ∈ Icc (0:ℝ) 1, c i t = q

structure CrossingCharts {m : ℕ} (c : Fin m → ℝ → P30) (q : P30) where
  time : {i // AtCrossing c q i} → ℝ
  graph : {i // AtCrossing c q i} → ℝ → ℝ
  window : {i // AtCrossing c q i} → Set ℝ
  center (i : {i // AtCrossing c q i}) : c i (time i) = q
  interior (i : {i // AtCrossing c q i}) : time i ∈ Ioo (0:ℝ) 1
  windowNear (i : {i // AtCrossing c q i}) : window i ∈ 𝓝 (time i)
  windowInterior (i : {i // AtCrossing c q i}) : window i ⊆ Ioo (0:ℝ) 1
  graphSmooth (i : {i // AtCrossing c q i}) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (graph i) q.1
  graphCenter (i : {i // AtCrossing c q i}) : graph i q.1 = q.2
  graphWindow (i : {i // AtCrossing c q i}) (t : ℝ) :
    t ∈ window i → (c i t).2 = graph i (c i t).1
  graphInj (i : {i // AtCrossing c q i}) : InjOn (fun t => (c i t).1) (window i)
  nonvertical (i : {i // AtCrossing c q i}) (t : ℝ) : t ∈ window i → (deriv (c i) t).1 ≠ 0
  imageNear (i : {i // AtCrossing c q i}) (W : Set ℝ) :
    W ∈ 𝓝 (time i) → (fun t => (c i t).1) '' W ∈ 𝓝 q.1
  slopes : Function.Injective (fun i => deriv (graph i) q.1)

theorem exists_crossingCharts {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
    {c : Fin m → ℝ → P30} (drawing : drawing30 p a b c) {q : P30} (notVertex : q ∉ range p)
    (horizontal : ∀ i t, t ∈ Icc (0:ℝ) 1 → c i t = q → (deriv (c i) t).1 ≠ 0) :
    Nonempty (CrossingCharts c q) := by
  classical
  let I := {i // AtCrossing c q i}
  have hits (i : I) : ∃ t, t ∈ Ioo (0:ℝ) 1 ∧ c i t = q :=
    (crossing_parameters_interior drawing notVertex i.property).exists
  choose t ht hq using hits
  have hc (i : Fin m) := (drawing.2.2.2.1 i).2.2.1
  have hnv (i : I) := horizontal i (t i) (Ioo_subset_Icc_self (ht i)) (hq i)
  let W (i : I) := Ioo (0:ℝ) 1 ∩ {u | (deriv (c i) u).1 ≠ 0}
  have near (i : I) : W i ∈ 𝓝 (t i) := Filter.inter_mem (isOpen_Ioo.mem_nhds (ht i))
    (eventually_horizontal_derivative_ne_zero (hc i) (hnv i))
  have chart (i : I) := local_horizontal_chart_for_neighborhood (near i) (hc i) (hnv i)
  choose g hs hcenter hderiv V hV hsub hgraph hinj himage using chart
  refine ⟨⟨t,g,V,hq,ht,hV,?_,?_,?_,?_,hinj,?_,?_,?_⟩⟩
  · exact fun i => (hsub i).trans inter_subset_left
  · intro i
    simpa only [hq i] using hs i
  · intro i
    simpa only [hq i] using hcenter i
  · exact fun i u hu => (hgraph i u hu).symm
  · exact fun i u hu => (hsub i hu).2
  · intro i S hS
    simpa only [hq i] using himage i S hS
  · intro i j he
    apply Subtype.ext
    by_contra ne
    have hije : c i (t i) = c j (t j) := (hq i).trans (hq j).symm
    have transv := (drawing.2.2.2.2 i j ne).2 (t i) (Ioo_subset_Icc_self (ht i))
      (t j) (Ioo_subset_Icc_self (ht j)) hije
    have hdi := (hderiv i).deriv
    have hdj := (hderiv j).deriv
    rw [hq i] at hdi
    rw [hq j] at hdj
    exact slope_ne_of_nonparallel (hnv i) (hnv j) transv (hdi.symm.trans (he.trans hdj))

theorem CrossingCharts.isolates {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
    {c : Fin m → ℝ → P30} {q : P30} (charts : CrossingCharts c q)
    (drawing : drawing30 p a b c) :
    ∃ r > 0, ∀ i t, t ∈ Icc (0:ℝ) 1 → c i t ∈ Metric.ball q r →
      ∃ hit : AtCrossing c q i, t ∈ _root_.interior (charts.window ⟨i,hit⟩) := by
  classical
  let W (i : Fin m) := if hit : AtCrossing c q i then _root_.interior (charts.window ⟨i,hit⟩) else ∅
  have hW (i : Fin m) : IsOpen (W i) := by
    by_cases hit : AtCrossing c q i <;> simp [W,hit,isOpen_interior]
  have captures (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (he : c i t = q) :
      t ∈ W i := by
    let hit : AtCrossing c q i := ⟨t,ht,he⟩
    let ii : {i // AtCrossing c q i} := ⟨i,hit⟩
    have eq : t = charts.time ii := (drawing.2.2.2.1 i).2.2.2.1 ht
      (Ioo_subset_Icc_self (charts.interior ii)) (he.trans (charts.center ii).symm)
    rw [show W i = _root_.interior (charts.window ii) by simp [W, hit, ii], eq]
    exact mem_interior_iff_mem_nhds.mpr (charts.windowNear ii)
  obtain ⟨r, hr, _, hcapt⟩ := isolate_drawing_location drawing q W hW captures
  refine ⟨r,hr,?_⟩
  intro i t ht hin
  have h := hcapt i t ht hin
  by_cases hit : AtCrossing c q i
  · exact ⟨hit, by simpa [W,hit] using h⟩
  · simp [W,hit] at h

theorem CrossingCharts.cutoffs {m : ℕ} {c : Fin m → ℝ → P30} {q : P30}
    (charts : CrossingCharts c q) (continuous : ∀ i, Continuous (c i))
    {h : ℝ} (hh : 0 < h) :
    ∃ χ : ∀ i, ContDiffBump (charts.time i), ∃ R > 0,
      (∀ (i : {i // AtCrossing c q i}) t, (χ i) t ≠ 0 → |(c i t).2 - q.2| < h/2) ∧
      (∀ (i : {i // AtCrossing c q i}) t, (c i t).2 ∉ Ioo (q.2-h) (q.2+h) →
        (χ i : ℝ → ℝ) =ᶠ[𝓝 t] 0) ∧
      (∀ i, ∀ x ∈ Icc (q.1-R) (q.1+R),
        ∃ t ∈ charts.window i ∩ Metric.ball (charts.time i) (χ i).rIn, (c i t).1 = x) ∧
      ∀ i t, t ∈ charts.window i → (c i t).1 ∈ Icc (q.1-R) (q.1+R) →
        t ∈ Metric.ball (charts.time i) (χ i).rIn := by
  let W (i : {i // AtCrossing c q i}) := {t | |(c i t).2-q.2| < h/2}
  have near (i : {i // AtCrossing c q i}) : W i ∈ 𝓝 (charts.time i) := by
    change (fun t => |(c i t).2-q.2|) ⁻¹' Iio (h/2) ∈ 𝓝 (charts.time i)
    apply ((continuous i).snd.continuousAt.sub continuousAt_const).abs.preimage_mem_nhds
    apply isOpen_Iio.mem_nhds
    simp [charts.center i, show 0 < h/2 by positivity]
  choose χ hsub _ hzero using (fun i => parameterCutoff_inside_neighborhood (near i))
  let U (i : {i // AtCrossing c q i}) :=
    charts.window i ∩ Metric.ball (charts.time i) (χ i).rIn
  have hn (i : {i // AtCrossing c q i}) : U i ∈ 𝓝 (charts.time i) :=
    Filter.inter_mem (charts.windowNear i) (Metric.ball_mem_nhds _ (χ i).rIn_pos)
  have joint : ∀ᶠ x in 𝓝 q.1, ∀ (i : {i // AtCrossing c q i}), x ∈ (fun t => (c i t).1) '' U i :=
    Filter.eventually_all.mpr fun i => charts.imageNear i _ (hn i)
  obtain ⟨R,hR,hjoint⟩ := Metric.mem_nhds_iff.mp joint
  have point (x : ℝ) (hx : x ∈ Icc (q.1-R/2) (q.1+R/2)) :
      ∀ (i : {i // AtCrossing c q i}), x ∈ (fun t => (c i t).1) '' U i := by
    apply hjoint
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨χ,R/2,by positivity,?_,?_,fun i x hx => point x hx i,?_⟩
  · intro i t ht
    apply hsub i
    apply Metric.mem_closedBall.mpr
    exact (lt_of_not_ge fun h => ht ((χ i).zero_of_le_dist h)).le
  · intro i t ht
    apply hzero i
    intro h
    have hb := abs_lt.mp (show |(c i t).2-q.2| < _ from h)
    exact ht ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · intro i t ht hx
    obtain ⟨u,hu,he⟩ := point _ hx i
    change (c i u).1 = (c i t).1 at he
    exact (charts.graphInj i hu.1 ht he) ▸ hu.2

theorem resolve_isolated_crossing {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
    {c : Fin m → ℝ → P30} (drawing : drawing30 p a b c) {q : P30}
    (notVertex : q ∉ range p)
    (horizontal : ∀ i t, t ∈ Icc (0:ℝ) 1 → c i t = q → (deriv (c i) t).1 ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (isolated : ∀ y ∈ eventPoints p c, y ∈ Metric.ball q ρ → y = q) :
    ∃ d region, q ∈ region ∧ region ⊆ Metric.ball q ρ ∧
      LocalReplacement p c d region ∧ ∀ y ∈ region, ¬ TripleAt d y := by
  classical
  let I := {i // AtCrossing c q i}
  let A : Set (Fin m) := {i | AtCrossing c q i}
  have smooth (i : Fin m) := (drawing.2.2.2.1 i).2.2.1
  obtain ⟨charts⟩ := exists_crossingCharts drawing notVertex horizontal
  obtain ⟨τ,hτ,hcapture⟩ := charts.isolates drawing
  let h := min τ ρ / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hhτ : h < τ := by dsimp [h]; linarith [min_le_left τ ρ]
  have hhρ : h < ρ := by dsimp [h]; linarith [min_le_right τ ρ]
  obtain ⟨χ,R,hR,safe,zero,rangeNear,cutOne⟩ :=
    charts.cutoffs (fun i => (smooth i).continuous) hh
  have hs (i : I) : ContDiffAt ℝ 2 (charts.graph i) q.1 :=
    (charts.graphSmooth i).of_le (by norm_num)
  obtain ⟨r,hr,hrR,s,derivG,smoothS,smallS,zeroS,roots,slopes,triple⟩ :=
    smooth_local_graph_perturbation charts.graph q.1 (show 0 < h/2 by positivity)
      (lt_min hR hh) hs (fun i j => (charts.graphCenter i).trans (charts.graphCenter j).symm)
      charts.slopes
  let X := Icc (q.1-r) (q.1+r)
  let Y := Ioo (q.2-h) (q.2+h)
  let region := X ×ˢ Y
  have hrh : r ≤ h := hrR.trans (min_le_right _ _)
  have subτ : region ⊆ Metric.ball q τ := rectangle_subset_isolation_ball (hrh.trans_lt hhτ) hhτ.le
  have subρ : region ⊆ Metric.ball q ρ := rectangle_subset_isolation_ball (hrh.trans_lt hhρ) hhρ.le
  have qreg : q ∈ region := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have subR : X ⊆ Icc (q.1-R) (q.1+R) := by
    have hrR' := hrR.trans (min_le_left _ _)
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let g (i : Fin m) : ℝ → ℝ := if hi : i ∈ A then charts.graph ⟨i,hi⟩ else 0
  let cutoff (i : Fin m) : ℝ → ℝ := if hi : i ∈ A then χ ⟨i,hi⟩ else 0
  let shift (i : Fin m) : ℝ → ℝ := if hi : i ∈ A then s ⟨i,hi⟩ else 0
  let d (i : Fin m) := shiftArc (c i) (cutoff i) (shift i)
  have g_active (i : I) : g i = charts.graph i := by simp [g,A,i.property]
  have cutoff_active (i : I) : cutoff i = χ i := by
    rcases i with ⟨i, hi⟩
    change (if h : i ∈ A then (χ ⟨i,h⟩ : ℝ → ℝ) else 0) = χ ⟨i,hi⟩
    rw [dite_eq_left (show i ∈ A from hi)]
  have shift_active (i : I) : shift i = s i := by simp [shift,A,i.property]
  have captures (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hin : c i t ∈ region) :
      ∃ hi : i ∈ A, t ∈ _root_.interior (charts.window ⟨i,hi⟩) :=
    hcapture i t ht (subτ hin)
  have activeOfHit (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hin : c i t ∈ region) :
      i ∈ A := (captures i t ht hin).elim fun hi _ => hi
  have chartsRect (i : I) : ArcGraphOn (c i) (g i) region X := by
    rw [g_active i]
    apply arcGraphOn_rectangle (V := charts.window i ∩ Metric.ball (charts.time i) (χ i).rIn)
    · exact (inter_subset_left.trans (charts.windowInterior i)).trans Ioo_subset_Icc_self
    · intro t ht
      have hχ : (χ i) t ≠ 0 := by rw [(χ i).eventuallyEq_one_of_mem_ball ht.2 |>.eq_of_nhds]; norm_num
      have hv := abs_lt.mp (safe i t hχ)
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · intro t ht hin
      obtain ⟨_, win⟩ := captures i t ht hin
      have hw : t ∈ charts.window i := interior_subset win
      exact ⟨hw,cutOne i t hw (subR hin.1)⟩
    · exact fun t ht => charts.graphWindow i t ht.1
    · exact (charts.graphInj i).mono inter_subset_left
    · exact fun _ hx => rangeNear i _ (subR hx)
  have vertices (v : Fin n) : p v ∉ region := by
    intro h
    exact notVertex ⟨v,isolated (p v) (Or.inl (mem_range_self v)) (subρ h)⟩
  have hpairs (i j : Fin m) (hij : i ≠ j) (z : ℝ × ℝ) (hz : ArcMeeting c i j z) :
      c i z.1 ∈ region ↔ i ∈ A ∧ j ∈ A := by
    constructor
    · intro hin
      exact ⟨activeOfHit i z.1 hz.1 hin,
        activeOfHit j z.2 hz.2.1 (hz.2.2 ▸ hin)⟩
    · rintro ⟨hi,hj⟩
      let ii : I := ⟨i,hi⟩
      let jj : I := ⟨j,hj⟩
      have h := ((drawing.2.2.2.2 i j hij).1).unique hz
        (show ArcMeeting c i j (charts.time ii, charts.time jj) from
          ⟨Ioo_subset_Icc_self (charts.interior ii), Ioo_subset_Icc_self (charts.interior jj),
            (charts.center ii).trans (charts.center jj).symm⟩)
      rw [congrArg Prod.fst h, charts.center ii]
      exact qreg
  have addedSmall (i : Fin m) (t : ℝ) : |cutoff i t * shift i (c i t).1| < h/2 := by
    by_cases hi : i ∈ A
    · let ii : I := ⟨i,hi⟩
      rw [show cutoff i = χ ii from cutoff_active ii, show shift i = s ii from shift_active ii, abs_mul]
      calc
        |(χ ii) t| * |s ii (c i t).1| ≤ 1 * |s ii (c i t).1| :=
          mul_le_mul_of_nonneg_right (by simpa only [abs_of_nonneg (χ ii).nonneg] using (χ ii).le_one)
            (abs_nonneg _)
        _ < h/2 := by simpa only [one_mul] using smallS ii (c i t).1
    · simp [cutoff,hi,show 0 < h/2 by positivity]
  have supported (i : Fin m) (t : ℝ) (hn : cutoff i t * shift i (c i t).1 ≠ 0) :
      (c i t).2 ∈ Icc (q.2-h+h/2) (q.2+h-h/2) := by
    have hi : i ∈ A := by by_contra he; simp [cutoff,he] at hn
    let ii : I := ⟨i,hi⟩
    have hχ : (χ ii) t ≠ 0 := by
      intro he
      apply hn
      rw [show cutoff i = χ ii from cutoff_active ii,he,zero_mul]
    have hv := abs_lt.mp (safe ii t hχ)
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have membership (i : Fin m) (t : ℝ) : c i t ∈ region ↔ d i t ∈ region :=
    shiftArc_region_membership (supported i t) (addedSmall i t)
  have graphAt (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hin : c i t ∈ region) :
      DifferentiableAt ℝ (g i) (c i t).1 ∧
      ((fun u => (c i u).2) =ᶠ[𝓝 t] fun u => g i (c i u).1) ∧ cutoff i =ᶠ[𝓝 t] 1 := by
    obtain ⟨hi, hw⟩ := captures i t ht hin
    let ii : I := ⟨i,hi⟩
    rw [show g i = charts.graph ii from g_active ii, show cutoff i = χ ii from cutoff_active ii]
    refine ⟨derivG ii _ hin.1, ?_, (χ ii).eventuallyEq_one_of_mem_ball
      (cutOne ii t (interior_subset hw) (subR hin.1))⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hw] with u hu
    exact charts.graphWindow ii u hu
  refine ⟨d,region,qreg,subρ,?_,?_⟩
  · refine chart_verticalShift_is_localReplacement A g cutoff shift hr vertices smooth ?_ ?_
      addedSmall supported ?_ ?_ activeOfHit
      (fun i hi => chartsRect ⟨i,hi⟩) ?_ hpairs ?_ ?_ graphAt
    · intro i
      by_cases hi : i ∈ A
      · rw [show cutoff i = χ ⟨i,hi⟩ from cutoff_active ⟨i,hi⟩]
        exact (χ ⟨i,hi⟩).contDiff
      · rw [show cutoff i = 0 by simp [cutoff,hi]]
        exact contDiff_const
    · intro i
      by_cases hi : i ∈ A
      · simpa only [shift_active ⟨i,hi⟩] using smoothS ⟨i,hi⟩
      · rw [show shift i = 0 by simp [shift,hi]]
        exact contDiff_const
    · intro i t ht
      by_cases hi : i ∈ A
      · rw [show cutoff i = χ ⟨i,hi⟩ from cutoff_active ⟨i,hi⟩]
        exact zero ⟨i,hi⟩ t ht
      · simp [cutoff,hi]
    · intro i x hx
      by_cases hi : i ∈ A
      · rw [show shift i = s ⟨i,hi⟩ from shift_active ⟨i,hi⟩]
        exact zeroS ⟨i,hi⟩ x hx
      · simp [shift,hi]
    · intro i t ht hin
      obtain ⟨hi, hw⟩ := captures i t ht hin
      exact charts.nonvertical ⟨i,hi⟩ t (interior_subset hw)
    · intro i hi j hj hij
      rw [show g i = charts.graph ⟨i,hi⟩ from g_active ⟨i,hi⟩,
        show g j = charts.graph ⟨j,hj⟩ from g_active ⟨j,hj⟩,
        show shift i = s ⟨i,hi⟩ from shift_active ⟨i,hi⟩,
        show shift j = s ⟨j,hj⟩ from shift_active ⟨j,hj⟩]
      exact roots ⟨i,hi⟩ ⟨j,hj⟩ (fun he => hij (congrArg Subtype.val he))
    · intro i hi j hj hij
      rw [show g i = charts.graph ⟨i,hi⟩ from g_active ⟨i,hi⟩,
        show g j = charts.graph ⟨j,hj⟩ from g_active ⟨j,hj⟩,
        show shift i = s ⟨i,hi⟩ from shift_active ⟨i,hi⟩,
        show shift j = s ⟨j,hj⟩ from shift_active ⟨j,hj⟩]
      exact slopes ⟨i,hi⟩ ⟨j,hj⟩ (fun he => hij (congrArg Subtype.val he))
  · apply noTripleAt_of_graphs A (fun i => g i + shift i)
    · exact fun i t ht hin => activeOfHit i t ht ((membership i t).mpr hin)
    · intro i hi
      exact shiftArc_preserves_chart (chartsRect ⟨i,hi⟩) (fun t _ => membership i t)
        (fun t ht hin => (graphAt i t ht hin).2.2.eq_of_nhds)
    · intro i hi j hj k hk hij hik hjk
      rw [show g i = charts.graph ⟨i,hi⟩ from g_active ⟨i,hi⟩,
        show g j = charts.graph ⟨j,hj⟩ from g_active ⟨j,hj⟩,
        show g k = charts.graph ⟨k,hk⟩ from g_active ⟨k,hk⟩,
        show shift i = s ⟨i,hi⟩ from shift_active ⟨i,hi⟩,
        show shift j = s ⟨j,hj⟩ from shift_active ⟨j,hj⟩,
        show shift k = s ⟨k,hk⟩ from shift_active ⟨k,hk⟩]
      exact triple ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ (fun he => hij (congrArg Subtype.val he))
        (fun he => hik (congrArg Subtype.val he)) (fun he => hjk (congrArg Subtype.val he))

end ConwayThrackle
