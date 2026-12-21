import Mathlib

namespace ConwayThrackle

open Set
open scoped Topology

def NoTripleValues {ι : Type*} (g : ι → ℝ → ℝ) (U : Set ℝ)
    (A : Finset ι) (offset : ι → ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ j → i ≠ k → j ≠ k →
    ∀ x ∈ U, g i x + offset i = g j x + offset j →
    g i x + offset i ≠ g k x + offset k

theorem exists_small_offsets_without_triple_values {ι : Type*} [DecidableEq ι] [Finite ι]
    (g : ι → ℝ → ℝ) (U : Set ℝ) (δ : ℝ) (hδ : 0 < δ)
    (diffInj : ∀ i j, i ≠ j → InjOn (fun x => g i x-g j x) U)
    (A : Finset ι) :
    ∃ offset : ι → ℝ, (∀ i ∈ A, |offset i| < δ) ∧ NoTripleValues g U A offset := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp [NoTripleValues]⟩
  | @insert a A ha ih =>
    obtain ⟨s, hs, htriple⟩ := ih
    let collision (j k : ι) := {x ∈ U | g j x+s j = g k x+s k}
    let banned (p : ι × ι) : Set ℝ :=
      if p.1 ≠ p.2 then
        (fun x => g p.1 x+s p.1-g a x) '' (collision p.1 p.2) else ∅
    have finiteBanned (p : ι × ι) : (banned p).Finite := by
      unfold banned
      split
      · apply Set.Finite.image
        apply Set.Subsingleton.finite
        intro x hx y hy
        apply diffInj p.1 p.2 ‹_› hx.1 hy.1
        dsimp
        linarith [hx.2,hy.2]
      · exact Set.finite_empty
    let excluded := ⋃ p : ι × ι, banned p
    have excludedFinite : excluded.Finite := Set.finite_iUnion finiteBanned
    obtain ⟨r, hr, hnot⟩ : ∃ r ∈ Ioo (-δ) δ, r ∉ excluded := by
      have hi : (Ioo (-δ) δ).Infinite := Set.Ioo_infinite (by linarith)
      by_contra! h
      exact hi (excludedFinite.subset h)
    let offset := Function.update s a r
    have hnew (j k : ι) (hjk : j ≠ k) (x : ℝ) (hx : x ∈ U)
        (hjkx : g j x + s j = g k x+s k) (he : g a x+r = g j x+s j) : False := by
      apply hnot
      apply Set.mem_iUnion.mpr
      refine ⟨(j,k), ?_⟩
      dsimp [banned]
      rw [ite_eq_left hjk]
      exact ⟨x,⟨hx,hjkx⟩,by linarith⟩
    refine ⟨offset, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [offset, Function.update_self, abs_lt] using (mem_Ioo.mp hr)
      · have hne : i ≠ a := fun he => ha (he ▸ hi)
        simpa [offset, Function.update_of_ne hne] using hs i hi
    · intro i hi j hj k hk hij hik hjk x hx he₁ he₂
      have nmem {i : ι} (hi : i ∈ A) : i ≠ a := fun he => ha (he ▸ hi)
      rcases Finset.mem_insert.mp hi with rfl | hiA
      · have hjA : j ∈ A := (Finset.mem_insert.mp hj).resolve_left hij.symm
        have hkA : k ∈ A := (Finset.mem_insert.mp hk).resolve_left hik.symm
        simp only [offset, Function.update_self, Function.update_of_ne (nmem hjA),
          Function.update_of_ne (nmem hkA)] at he₁ he₂
        exact hnew j k hjk x hx (he₁.symm.trans he₂) he₁
      · rcases Finset.mem_insert.mp hj with rfl | hjA
        · have hkA : k ∈ A := (Finset.mem_insert.mp hk).resolve_left hjk.symm
          simp only [offset, Function.update_self, Function.update_of_ne (nmem hiA),
            Function.update_of_ne (nmem hkA)] at he₁ he₂
          exact hnew i k hik x hx he₂ he₁.symm
        · rcases Finset.mem_insert.mp hk with rfl | hkA
          · simp only [offset, Function.update_self, Function.update_of_ne (nmem hiA),
              Function.update_of_ne (nmem hjA)] at he₁ he₂
            exact hnew i j hij x hx he₁ he₂.symm
          · simp only [offset, Function.update_of_ne (nmem hiA), Function.update_of_ne (nmem hjA),
              Function.update_of_ne (nmem hkA)] at he₁ he₂
            exact htriple i hiA j hjA k hkA hij hik hjk x hx he₁ he₂

/-- A cutoff translation preserves a unique crossing when the difference of the
original graphs is strictly increasing and the cutoff is one near the crossing. -/
theorem cutoff_crossing_of_strictMono {f cutoff : ℝ → ℝ} {l u a b δ v : ℝ}
    (hla : l ≤ a) (hab : a < b) (hbu : b ≤ u)
    (hv : |v| < δ)
    (hmono : StrictMonoOn f (Icc l u))
    (hcont : ContinuousOn f (Icc l u))
    (hleft : f a ≤ -δ) (hright : δ ≤ f b)
    (hcut : ∀ x ∈ Icc l u, |cutoff x| ≤ 1)
    (hone : ∀ x ∈ Icc a b, cutoff x = 1) :
    ∃! x, x ∈ Icc l u ∧ f x + v * cutoff x = 0 := by
  have hcore : Icc a b ⊆ Icc l u := Icc_subset_Icc hla hbu
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hv' := abs_lt.mp hv
  have hz : 0 ∈ Icc ((fun x => f x + v) a) ((fun x => f x + v) b) :=
    ⟨by dsimp; linarith, by dsimp; linarith⟩
  obtain ⟨x, hx, hx0⟩ :=
    intermediate_value_Icc hab.le ((hcont.mono hcore).add continuousOn_const) hz
  change f x + v = 0 at hx0
  have hzero_core (y : ℝ) (hy : y ∈ Icc l u) (he : f y + v * cutoff y = 0) :
      y ∈ Icc a b := by
    have hsmall : |v * cutoff y| < δ := by
      rw [abs_mul]
      calc
        |v| * |cutoff y| ≤ |v| * 1 :=
          mul_le_mul_of_nonneg_left (hcut y hy) (abs_nonneg v)
        _ < δ := by simpa only [mul_one] using hv
    have hsmall' := abs_lt.mp hsmall
    exact ⟨by
      by_contra! h
      have hya := hmono hy (hcore ha) h
      linarith,
      by
        by_contra! h
        have hyb := hmono (hcore hb) hy h
        linarith⟩
  refine ⟨x, ⟨hcore hx, ?_⟩, ?_⟩
  · simpa only [hone x hx, mul_one] using hx0
  · rintro y ⟨hy, he⟩
    have hyCore := hzero_core y hy he
    rw [hone y hyCore, mul_one] at he
    exact hmono.injOn hy (hcore hx) (by linarith)

/-- Simultaneous small translations split a multiple crossing into separate
pairwise crossings. All changes use a single cutoff supported in the local chart. -/
theorem separate_graph_crossings {ι : Type*} [DecidableEq ι] [Finite ι]
    (g : ι → ℝ → ℝ) (A : Finset ι) (cutoff : ℝ → ℝ) {l u a b δ : ℝ}
    (hla : l ≤ a) (hab : a < b) (hbu : b ≤ u) (hδ : 0 < δ)
    (cont : ∀ i ∈ A, ContinuousOn (g i) (Icc l u))
    (order : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      (StrictMonoOn (fun x => g i x - g j x) (Icc l u) ∧
        g i a - g j a ≤ -δ ∧ δ ≤ g i b - g j b) ∨
      (StrictMonoOn (fun x => g j x - g i x) (Icc l u) ∧
        g j a - g i a ≤ -δ ∧ δ ≤ g j b - g i b))
    (hcut : ∀ x ∈ Icc l u, |cutoff x| ≤ 1)
    (hone : ∀ x ∈ Icc a b, cutoff x = 1) :
    ∃ s : ι → ℝ, (∀ i ∈ A, |s i| < δ / 2) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∃! x, x ∈ Icc l u ∧
        g i x + s i * cutoff x = g j x + s j * cutoff x) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j →
        ∀ x ∈ Icc l u, g i x + s i * cutoff x = g j x + s j * cutoff x →
        x ∈ Ioo a b) ∧
      (∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ j → i ≠ k → j ≠ k →
        ∀ x ∈ Icc l u, g i x + s i * cutoff x = g j x + s j * cutoff x →
        g i x + s i * cutoff x ≠ g k x + s k * cutoff x) := by
  classical
  let subtypeG (i : A) := g i
  have inj (i j : A) (hij : i ≠ j) :
      InjOn (fun x => subtypeG i x - subtypeG j x) (Icc l u) := by
    rcases order i i.property j j.property (fun h => hij (Subtype.ext h)) with h | h
    · exact h.1.injOn
    · intro x hx y hy he
      change g i x - g j x = g i y - g j y at he
      exact h.1.injOn hx hy (by linarith)
  obtain ⟨s, hs, htriple⟩ :=
    exists_small_offsets_without_triple_values subtypeG (Icc l u) (δ / 2)
      (by positivity) inj Finset.univ
  let shift (i : ι) := if hi : i ∈ A then s ⟨i,hi⟩ else 0
  have small (i : ι) (hi : i ∈ A) : |shift i| < δ / 2 := by
    simpa [shift, hi] using hs ⟨i,hi⟩ (Finset.mem_univ _)
  have crossing (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ A)
      (h : StrictMonoOn (fun x => g i x - g j x) (Icc l u) ∧
        g i a - g j a ≤ -δ ∧ δ ≤ g i b - g j b) :
      ∃! x, x ∈ Icc l u ∧ g i x + shift i * cutoff x = g j x + shift j * cutoff x := by
    have hv : |shift i - shift j| < δ := by
      calc
        |shift i - shift j| ≤ |shift i| + |shift j| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (shift i) (-shift j)
        _ < δ := by linarith [small i hi, small j hj]
    have he (x : ℝ) : (g i x - g j x + (shift i - shift j) * cutoff x = 0) ↔
        (g i x + shift i * cutoff x = g j x + shift j * cutoff x) := by
      rw [sub_mul]
      constructor <;> intro hz <;> linarith
    simpa only [he] using cutoff_crossing_of_strictMono hla hab hbu hv h.1
      ((cont i hi).sub (cont j hj)) h.2.1 h.2.2 hcut hone
  have core (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ A) (hij : i ≠ j)
      (x : ℝ) (hx : x ∈ Icc l u) (he : g i x + shift i * cutoff x = g j x + shift j * cutoff x) :
      x ∈ Ioo a b := by
      have hsmall : |(shift i - shift j) * cutoff x| < δ := by
        rw [abs_mul]
        calc
          |shift i - shift j| * |cutoff x| ≤ |shift i - shift j| * 1 :=
            mul_le_mul_of_nonneg_left (hcut x hx) (abs_nonneg _)
          _ ≤ |shift i| + |shift j| := by
            simpa only [mul_one, sub_eq_add_neg, abs_neg] using abs_add_le (shift i) (-shift j)
          _ < δ := by linarith [small i hi, small j hj]
      have hsmall' := abs_lt.mp hsmall
      rw [sub_mul] at hsmall'
      have ha : a ∈ Icc l u := ⟨hla, hab.le.trans hbu⟩
      have hb : b ∈ Icc l u := ⟨hla.trans hab.le, hbu⟩
      rcases order i hi j hj hij with ha' | ha'
      all_goals
        constructor
        · by_contra! h
          have := ha'.1.monotoneOn hx ha h
          linarith [ha'.2.1, hsmall'.1, hsmall'.2]
        · by_contra! h
          have := ha'.1.monotoneOn hb hx h
          linarith [ha'.2.2, hsmall'.1, hsmall'.2]
  refine ⟨shift, small, ?_, core, ?_⟩
  · intro i hi j hj hij
    rcases order i hi j hj hij with h | h
    · exact crossing i hi j hj h
    · obtain ⟨x, hx, huniq⟩ := crossing j hj i hi h
      exact ⟨x, ⟨hx.1, hx.2.symm⟩, fun y hy => huniq y ⟨hy.1, hy.2.symm⟩⟩
  · intro i hi j hj k hk hij hik hjk x hx he₁ he₂
    have hcore := Ioo_subset_Icc_self (core i hi j hj hij x hx he₁)
    simp only [hone x hcore, mul_one, shift, dite_eq_left hi, dite_eq_left hj,
      dite_eq_left hk] at he₁ he₂
    exact htriple ⟨i,hi⟩ (Finset.mem_univ _) ⟨j,hj⟩ (Finset.mem_univ _)
      ⟨k,hk⟩ (Finset.mem_univ _) (fun h => hij (congrArg Subtype.val h))
      (fun h => hik (congrArg Subtype.val h)) (fun h => hjk (congrArg Subtype.val h))
      x hx he₁ he₂

/-- Distinct slopes at a common point give a common interval of strict
monotonicity, with the order determined by the slopes at the point. -/
theorem strictly_ordered_graphs_near_crossing {ι : Type*} [Finite ι]
    (g : ι → ℝ → ℝ) (c : ℝ) {R : ℝ} (hR : 0 < R)
    (smooth : ∀ i, ContDiffAt ℝ 2 (g i) c) :
    ∃ r > 0, r ≤ R ∧ (∀ i, ∀ x ∈ Icc (c - r) (c + r), DifferentiableAt ℝ (g i) x) ∧
      (∀ i j, deriv (g j) c < deriv (g i) c →
        (∀ x ∈ Icc (c - r) (c + r), deriv (g j) x < deriv (g i) x) ∧
        StrictMonoOn (fun x => g i x - g j x) (Icc (c - r) (c + r))) := by
  have hdiff : ∀ᶠ x in 𝓝 c, ∀ i, DifferentiableAt ℝ (g i) x := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((smooth i).eventually (by norm_num)).mono (fun x hx =>
      hx.differentiableAt (by norm_num))
  have hderiv (i : ι) : ContinuousAt (deriv (g i)) c :=
    ((smooth i).derivWithin (m := 0) (by norm_num)).continuousAt
  have hord : ∀ᶠ x in 𝓝 c, ∀ i j, deriv (g j) c < deriv (g i) c →
      deriv (g j) x < deriv (g i) x := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : deriv (g j) c < deriv (g i) c
    · have hpos : 0 < deriv (g i) c - deriv (g j) c := sub_pos.mpr h
      have hmem := (hderiv i).sub (hderiv j) |>.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (show deriv (g i) c - deriv (g j) c ∈ Ioi (0 : ℝ) from hpos))
      filter_upwards [hmem] with x hx _
      exact sub_pos.mp hx
    · exact Filter.Eventually.of_forall (fun x hc => (h hc).elim)
  obtain ⟨ε, hε, hall⟩ := Metric.mem_nhds_iff.mp (hdiff.and hord)
  let r := min R (ε / 2)
  have hsmall : r ≤ ε / 2 := min_le_right _ _
  have hlocal (x : ℝ) (hx : x ∈ Icc (c - r) (c + r)) :=
    hall (show x ∈ Metric.ball c ε by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, hsmall], by linarith [hx.2, hsmall]⟩)
  refine ⟨r, lt_min hR (by positivity), min_le_left _ _, ?_, ?_⟩
  · intro i x hx
    exact (hlocal x hx).1 i
  · intro i j hij
    refine ⟨fun x hx => (hlocal x hx).2 i j hij, ?_⟩
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      exact (((hlocal x hx).1 i).continuousAt.sub
        ((hlocal x hx).1 j).continuousAt).continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx
      change 0 < deriv (g i - g j) x
      rw [(((hlocal x hx').1 i).hasDerivAt.sub ((hlocal x hx').1 j).hasDerivAt).deriv]
      exact sub_pos.mpr ((hlocal x hx').2 i j hij)

theorem graph_crossing_margins {ι : Type*} [Finite ι] (g : ι → ℝ → ℝ)
    {c a b l u : ℝ} (hla : l ≤ a) (hac : a < c) (hcb : c < b) (hbu : b ≤ u)
    (meet : ∀ i j, g i c = g j c)
    (mono : ∀ i j, deriv (g j) c < deriv (g i) c →
      StrictMonoOn (fun x => g i x - g j x) (Icc l u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ i j, deriv (g j) c < deriv (g i) c →
      g i a - g j a ≤ -δ ∧ δ ≤ g i b - g j b := by
  let margin (i j : ι) : ℝ :=
    if deriv (g j) c < deriv (g i) c then
      min (-(g i a - g j a)) (g i b - g j b) else ε
  have margin_pos (i j : ι) : 0 < margin i j := by
    unfold margin
    split_ifs with h
    · have ha : a ∈ Icc l u := ⟨hla, hac.le.trans (hcb.le.trans hbu)⟩
      have hc : c ∈ Icc l u := ⟨hla.trans hac.le, hcb.le.trans hbu⟩
      have hb : b ∈ Icc l u := ⟨(hla.trans hac.le).trans hcb.le, hbu⟩
      have hleft := mono i j h ha hc hac
      have hright := mono i j h hc hb hcb
      dsimp at hleft hright
      exact lt_min (by linarith [meet i j]) (by linarith [meet i j])
    · exact hε
  let bounds : Finset ℝ := insert ε (Set.finite_range (fun p : ι × ι => margin p.1 p.2)).toFinset
  have hbounds : bounds.Nonempty := ⟨ε, Finset.mem_insert_self _ _⟩
  let δ := bounds.min' hbounds
  have hδ : δ ∈ bounds := Finset.min'_mem bounds hbounds
  refine ⟨δ, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), ?_⟩
  · rcases Finset.mem_insert.mp hδ with hd | hd
    · exact hd.symm ▸ hε
    · have hm : δ ∈ Set.range (fun p : ι × ι => margin p.1 p.2) := by simpa using hd
      obtain ⟨⟨i,j⟩, hi⟩ := hm
      exact hi ▸ margin_pos i j
  · intro i j h
    have hin : margin i j ∈ Set.range (fun p : ι × ι => margin p.1 p.2) := ⟨(i,j),rfl⟩
    have hm : margin i j ∈ bounds := Finset.mem_insert_of_mem (by simp [hin])
    have hle : δ ≤ margin i j := Finset.min'_le bounds (margin i j) hm
    rw [show margin i j = min (-(g i a - g j a)) (g i b - g j b) by simp [margin, h]] at hle
    exact ⟨by linarith [(le_min_iff.mp hle).1], (le_min_iff.mp hle).2⟩

/-- A finite family of smooth local graphs meeting at a point with distinct
slopes admits arbitrarily small smooth vertical perturbations. The perturbed
graphs are unchanged near the chart boundary and meet only in transverse pairs. -/
theorem smooth_local_graph_perturbation {ι : Type*} [Finite ι]
    (g : ι → ℝ → ℝ) (c : ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (smooth : ∀ i, ContDiffAt ℝ 2 (g i) c)
    (meet : ∀ i j, g i c = g j c)
    (slopes : Function.Injective (fun i => deriv (g i) c)) :
    ∃ r > 0, r ≤ R ∧ ∃ shift : ι → ℝ → ℝ,
      (∀ i, ∀ x ∈ Icc (c-r) (c+r), DifferentiableAt ℝ (g i) x) ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shift i)) ∧
      (∀ i x, |shift i x| < ε) ∧
      (∀ i x, 3 * r / 4 ≤ |x - c| → shift i x = 0) ∧
      (∀ i j, i ≠ j → ∃! x, x ∈ Icc (c - r) (c + r) ∧
        (g i + shift i) x = (g j + shift j) x) ∧
      (∀ i j, i ≠ j → ∀ x ∈ Icc (c - r) (c + r),
        (g i + shift i) x = (g j + shift j) x →
        deriv (g i + shift i) x ≠ deriv (g j + shift j) x) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x ∈ Icc (c - r) (c + r),
        (g i + shift i) x = (g j + shift j) x →
        (g i + shift i) x ≠ (g k + shift k) x) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨r, hr, hrR, hdiff, hord⟩ := strictly_ordered_graphs_near_crossing g c hR smooth
  let l := c - r
  let u := c + r
  let a := c - r / 2
  let b := c + r / 2
  have hla : l ≤ a := by dsimp [l, a]; linarith
  have hbu : b ≤ u := by dsimp [b, u]; linarith
  have hac : a < c := by dsimp [a]; linarith
  have hcb : c < b := by dsimp [b]; linarith
  let cutoff : ContDiffBump c := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  obtain ⟨δ, hδ, hδε, margins⟩ := graph_crossing_margins g hla hac hcb hbu meet
    (fun i j h => (hord i j h).2) hε
  have hcut (x : ℝ) (_ : x ∈ Icc l u) : |cutoff x| ≤ 1 := by
    rw [abs_of_nonneg cutoff.nonneg]
    exact cutoff.le_one
  have hone (x : ℝ) (hx : x ∈ Icc a b) : cutoff x = 1 := by
    apply cutoff.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |x - c| ≤ r / 2
    change c - r / 2 ≤ x ∧ x ≤ c + r / 2 at hx
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨s, small, pair, core, triple⟩ := separate_graph_crossings g Finset.univ cutoff
    hla (hac.trans hcb) hbu hδ
    (fun i _ x hx => (hdiff i x hx).continuousAt.continuousWithinAt)
    (fun i _ j _ h => (lt_or_gt_of_ne (fun he => h (slopes he))).elim
      (fun hlt => Or.inr ⟨(hord j i hlt).2, margins j i hlt⟩)
      (fun hgt => Or.inl ⟨(hord i j hgt).2, margins i j hgt⟩)) hcut hone
  let shift (i : ι) (x : ℝ) := s i * cutoff x
  refine ⟨r, hr, hrR, shift, hdiff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact contDiff_const.mul cutoff.contDiff
  · intro i x
    rw [show shift i x = s i * cutoff x from rfl, abs_mul]
    calc
      |s i| * |cutoff x| ≤ |s i| * 1 := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [abs_of_nonneg cutoff.nonneg] using cutoff.le_one (x := x)
      _ < ε := by rw [mul_one]; linarith [small i (Finset.mem_univ i)]
  · intro i x hx
    have hzero := cutoff.zero_of_le_dist (show cutoff.rOut ≤ dist x c by
      simpa only [Real.dist_eq] using hx)
    simp [shift, hzero]
  · intro i j hij
    exact pair i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  · intro i j hij x hx he
    have hc := core i (Finset.mem_univ _) j (Finset.mem_univ _) hij x hx he
    have heq := cutoff.eventuallyEq_one_of_mem_ball (x := x) (by
      rw [Metric.mem_ball, Real.dist_eq]
      change c - r / 2 < x ∧ x < c + r / 2 at hc
      change |x - c| < r / 2
      exact abs_lt.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    have hd (k : ι) : deriv (g k + shift k) x = deriv (g k) x := by
      have hloc : g k + shift k =ᶠ[𝓝 x] fun y => g k y + s k := by
        filter_upwards [heq] with y hy
        simp [shift, hy]
      rw [Filter.EventuallyEq.deriv_eq hloc]
      exact ((hdiff k x hx).hasDerivAt.add_const (s k)).deriv
    rw [hd i, hd j]
    rcases lt_or_gt_of_ne (fun he => hij (slopes he)) with h | h
    · exact ((hord j i h).1 x hx).ne
    · exact ((hord i j h).1 x hx).ne.symm
  · intro i j k hij hik hjk
    exact triple i (Finset.mem_univ _) j (Finset.mem_univ _) k (Finset.mem_univ _) hij hik hjk

end ConwayThrackle
