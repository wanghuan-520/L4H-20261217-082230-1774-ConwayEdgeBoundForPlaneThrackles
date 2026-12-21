import FiniteReplacement
import GraphShifts

namespace ConwayThrackle

open Set
open scoped Topology

theorem deriv_second_of_graph {arc : ℝ → P30} {g : ℝ → ℝ} {t : ℝ}
    (harc : DifferentiableAt ℝ arc t)
    (hg : DifferentiableAt ℝ g (arc t).1)
    (graph : (fun u => (arc u).2) =ᶠ[𝓝 t] fun u => g (arc u).1) :
    (deriv arc t).2 = deriv g (arc t).1 * (deriv arc t).1 := by
  have hfirst : HasDerivAt (fun u => (arc u).1) (deriv arc t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t harc.hasDerivAt
  have hsecond : HasDerivAt (fun u => (arc u).2) (deriv arc t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t harc.hasDerivAt
  have hgraph := hg.hasDerivAt.comp t hfirst
  exact hsecond.deriv.symm.trans (graph.deriv_eq.trans hgraph.deriv)

theorem nonparallel_of_distinct_graph_slopes {first second : P30} {slope₁ slope₂ : ℝ}
    (hx : first.1 ≠ 0)
    (hfirst : first.2 = slope₁ * first.1)
    (hsecond : second.2 = slope₂ * second.1)
    (hne : slope₁ ≠ slope₂) :
    ∀ r : ℝ, first ≠ r • second := by
  intro r heq
  have h₁ : first.1 = r * second.1 := congrArg Prod.fst heq
  have h₂ : first.2 = r * second.2 := congrArg Prod.snd heq
  rw [hfirst, hsecond, ← mul_left_comm slope₂ r, ← h₁] at h₂
  exact hne (mul_right_cancel₀ hx h₂)

theorem slope_ne_of_nonparallel {first second : P30} (hfirst : first.1 ≠ 0)
    (hsecond : second.1 ≠ 0) (hne : ∀ r : ℝ, first ≠ r • second) :
    first.2 / first.1 ≠ second.2 / second.1 := by
  intro hs
  apply hne (first.1 / second.1)
  apply Prod.ext
  · change first.1 = (first.1 / second.1) * second.1
    field_simp
  · change first.2 = (first.1 / second.1) * second.2
    field_simp at hs ⊢
    linarith only [hs]

theorem transversal_of_local_graphs {arc₁ arc₂ : ℝ → P30} {g₁ g₂ : ℝ → ℝ}
    {t u : ℝ} (arcDiff₁ : DifferentiableAt ℝ arc₁ t)
    (arcDiff₂ : DifferentiableAt ℝ arc₂ u)
    (graphDiff₁ : DifferentiableAt ℝ g₁ (arc₁ t).1)
    (graphDiff₂ : DifferentiableAt ℝ g₂ (arc₂ u).1)
    (hvertical : (deriv arc₁ t).1 ≠ 0)
    (graph₁ : (fun s => (arc₁ s).2) =ᶠ[𝓝 t] fun s => g₁ (arc₁ s).1)
    (graph₂ : (fun s => (arc₂ s).2) =ᶠ[𝓝 u] fun s => g₂ (arc₂ s).1)
    (slopes : deriv g₁ (arc₁ t).1 ≠ deriv g₂ (arc₂ u).1) :
    ∀ r : ℝ, deriv arc₁ t ≠ r • deriv arc₂ u :=
  nonparallel_of_distinct_graph_slopes hvertical
    (deriv_second_of_graph arcDiff₁ graphDiff₁ graph₁)
    (deriv_second_of_graph arcDiff₂ graphDiff₂ graph₂) slopes

def ArcGraphOn (arc : ℝ → P30) (g : ℝ → ℝ) (region : Set P30) (U : Set ℝ) : Prop :=
  BijOn (fun t => (arc t).1) {t | t ∈ Icc (0:ℝ) 1 ∧ arc t ∈ region} U ∧
  (∀ t ∈ Icc (0:ℝ) 1, arc t ∈ region → (arc t).2 = g (arc t).1)

theorem arcGraphOn_rectangle {arc : ℝ → P30} {g : ℝ → ℝ} {V U Y : Set ℝ}
    (time : V ⊆ Icc (0:ℝ) 1)
    (safe : MapsTo (fun t => (arc t).2) V Y)
    (captures : ∀ t ∈ Icc (0:ℝ) 1, arc t ∈ U ×ˢ Y → t ∈ V)
    (graph : ∀ t ∈ V, (arc t).2 = g (arc t).1)
    (inj : InjOn (fun t => (arc t).1) V)
    (surj : SurjOn (fun t => (arc t).1) V U) :
    ArcGraphOn arc g (U ×ˢ Y) U := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun t ht => ht.2.1
  · intro t ht u hu h
    exact inj (captures t ht.1 ht.2) (captures u hu.1 hu.2) h
  · intro x hx
    obtain ⟨t, ht, he⟩ := surj hx
    change (arc t).1 = x at he
    have hX : (arc t).1 ∈ U := he.symm ▸ hx
    exact ⟨t, ⟨time ht, hX, safe ht⟩, he⟩
  · intro t ht h
    exact graph t (captures t ht h)

theorem rectangle_subset_isolation_ball {q : P30} {w h r : ℝ}
    (hw : w < r) (hh : h ≤ r) :
    Icc (q.1 - w) (q.1 + w) ×ˢ Ioo (q.2 - h) (q.2 + h) ⊆ Metric.ball q r := by
  intro p hp
  obtain ⟨⟨hxl,hxu⟩,⟨hyl,hyu⟩⟩ := hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem unique_meeting_of_graph_crossing {m : ℕ} {d : Fin m → ℝ → P30}
    {i j : Fin m} {g h : ℝ → ℝ} {region : Set P30} {U : Set ℝ}
    (ci : ArcGraphOn (d i) g region U) (cj : ArcGraphOn (d j) h region U)
    (root : ∃! x, x ∈ U ∧ g x = h x) :
    ∃! z, ArcMeeting d i j z ∧ d i z.1 ∈ region := by
  obtain ⟨x, hx, huniq⟩ := root
  obtain ⟨t, ht, htx⟩ := ci.1.surjOn hx.1
  obtain ⟨u, hu, hux⟩ := cj.1.surjOn hx.1
  change (d i t).1 = x at htx
  change (d j u).1 = x at hux
  have he : d i t = d j u := by
    apply Prod.ext (htx.trans hux.symm)
    rw [ci.2 t ht.1 ht.2, cj.2 u hu.1 hu.2, htx, hux, hx.2]
  refine ⟨(t,u), ⟨⟨ht.1,hu.1,he⟩,ht.2⟩, ?_⟩
  rintro ⟨v,w⟩ ⟨⟨hv,hw,he'⟩,hin⟩
  have hj : d j w ∈ region := he' ▸ hin
  have hfirst := congrArg Prod.fst he'
  have hsecond := congrArg Prod.snd he'
  have hcross : g (d i v).1 = h (d i v).1 := by
    rw [← ci.2 v hv hin, hfirst, ← cj.2 w hw hj, hsecond]
  have hvx : (d i v).1 = x := huniq _ ⟨ci.1.mapsTo ⟨hv,hin⟩,hcross⟩
  have hwx : (d j w).1 = x := hfirst.symm.trans hvx
  exact Prod.ext (ci.1.injOn ⟨hv,hin⟩ ht (hvx.trans htx.symm))
    (cj.1.injOn ⟨hw,hj⟩ hu (hwx.trans hux.symm))

theorem localReplacement_of_graphs {n m : ℕ}
    {p : Fin n → P30} {c d : Fin m → ℝ → P30} {region : Set P30} {U : Set ℝ}
    (active : Set (Fin m)) (g : Fin m → ℝ → ℝ)
    (vertices : ∀ v, p v ∉ region)
    (smooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d i))
    (membership : ∀ i t, t ∈ Icc (0:ℝ) 1 → (c i t ∈ region ↔ d i t ∈ region))
    (outside : ∀ i t, t ∈ Icc (0:ℝ) 1 → c i t ∉ region →
      d i t = c i t ∧ deriv (d i) t = deriv (c i) t)
    (inside : ∀ i t, t ∈ Icc (0:ℝ) 1 → d i t ∈ region → i ∈ active)
    (chart : ∀ i ∈ active, ArcGraphOn (d i) (g i) region U)
    (horizontal : ∀ i t, t ∈ Icc (0:ℝ) 1 → d i t ∈ region → (deriv (d i) t).1 ≠ 0)
    (oldPairs : ∀ i j, i ≠ j → ∀ z, ArcMeeting c i j z →
      (c i z.1 ∈ region ↔ i ∈ active ∧ j ∈ active))
    (roots : ∀ i ∈ active, ∀ j ∈ active, i ≠ j → ∃! x, x ∈ U ∧ g i x = g j x)
    (slopes : ∀ i ∈ active, ∀ j ∈ active, i ≠ j → ∀ x ∈ U, g i x = g j x →
      deriv (g i) x ≠ deriv (g j) x)
    (graphAt : ∀ i t, t ∈ Icc (0:ℝ) 1 → d i t ∈ region →
      DifferentiableAt ℝ (g i) (d i t).1 ∧
      ((fun u => (d i u).2) =ᶠ[𝓝 t] fun u => g i (d i u).1)) :
    LocalReplacement p c d region := by
  refine ⟨vertices,smooth,membership,outside,?_,?_,?_,?_⟩
  · intro i t ht u hu he
    exact (chart i (inside i t ht.1 ht.2)).1.injOn ht hu (congrArg Prod.fst he)
  · intro i t ht h he
    exact horizontal i t ht h (congrArg Prod.fst he)
  · intro i j hij z hz
    constructor
    · intro h
      obtain ⟨hi,hj⟩ := (oldPairs i j hij z hz).mp h
      exact unique_meeting_of_graph_crossing (chart i hi) (chart j hj) (roots i hi j hj hij)
    · intro hout y hy h
      have hj : d j y.2 ∈ region := hy.2.2 ▸ h
      exact hout ((oldPairs i j hij z hz).mpr ⟨inside i y.1 hy.1 h, inside j y.2 hy.2.1 hj⟩)
  · intro i j hij z hz h
    have hj : d j z.2 ∈ region := hz.2.2 ▸ h
    have ia := inside i z.1 hz.1 h
    have ja := inside j z.2 hz.2.1 hj
    have he := congrArg Prod.fst hz.2.2
    have heY := congrArg Prod.snd hz.2.2
    have hx := (chart i ia).1.mapsTo ⟨hz.1,h⟩
    have cross : g i (d i z.1).1 = g j (d i z.1).1 := by
      rw [← (chart i ia).2 z.1 hz.1 h, he, ← (chart j ja).2 z.2 hz.2.1 hj, heY]
    have ds := slopes i ia j ja hij _ hx cross
    have gf := graphAt i z.1 hz.1 h
    have gg := graphAt j z.2 hz.2.1 hj
    apply transversal_of_local_graphs ((smooth i).differentiable (by simp) z.1)
      ((smooth j).differentiable (by simp) z.2) gf.1 gg.1 (horizontal i z.1 hz.1 h) gf.2 gg.2
    rwa [← he]

theorem noTripleAt_of_graphs {m : ℕ} {d : Fin m → ℝ → P30}
    {region : Set P30} {U : Set ℝ}
    (active : Set (Fin m)) (g : Fin m → ℝ → ℝ)
    (inside : ∀ i t, t ∈ Icc (0:ℝ) 1 → d i t ∈ region → i ∈ active)
    (chart : ∀ i ∈ active, ArcGraphOn (d i) (g i) region U)
    (triple : ∀ i ∈ active, ∀ j ∈ active, ∀ k ∈ active,
      i ≠ j → i ≠ k → j ≠ k → ∀ x ∈ U, g i x = g j x → g i x ≠ g k x) :
    ∀ q ∈ region, ¬ TripleAt d q := by
  intro q hq
  rintro ⟨i,j,k,t,u,v,hij,hik,hjk,ht,hu,hv,hit,hju,hkv⟩
  have graphs (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (he : d i t = q) :
      i ∈ active ∧ q.1 ∈ U ∧ q.2 = g i q.1 := by
    have hreg : d i t ∈ region := he.symm ▸ hq
    have ia := inside i t ht hreg
    have hX : (d i t).1 ∈ U := (chart i ia).1.mapsTo ⟨ht,hreg⟩
    have hY := (chart i ia).2 t ht hreg
    rw [he] at hX hY
    exact ⟨ia,hX,hY⟩
  obtain ⟨hia,hX,hi⟩ := graphs i t ht hit
  obtain ⟨hja,_,hj⟩ := graphs j u hu hju
  obtain ⟨hka,_,hk⟩ := graphs k v hv hkv
  exact triple i hia j hja k hka hij hik hjk q.1 hX (hi.symm.trans hj) (hi.symm.trans hk)

end ConwayThrackle
