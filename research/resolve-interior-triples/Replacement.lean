import IsolatingDisk

namespace ConwayThrackle

open Set

def ArcMeeting {m : ℕ} (c : Fin m → ℝ → P30) (i j : Fin m) (z : ℝ × ℝ) : Prop :=
  z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc (0:ℝ) 1 ∧ c i z.1 = c j z.2

def LocalReplacement {n m : ℕ} (p : Fin n → P30) (c d : Fin m → ℝ → P30)
    (region : Set P30) : Prop :=
  (∀ v, p v ∉ region) ∧
  (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d i)) ∧
  (∀ i t, t ∈ Icc (0:ℝ) 1 → (c i t ∈ region ↔ d i t ∈ region)) ∧
  (∀ i t, t ∈ Icc (0:ℝ) 1 → c i t ∉ region →
    d i t = c i t ∧ deriv (d i) t = deriv (c i) t) ∧
  (∀ i, InjOn (d i) {t | t ∈ Icc (0:ℝ) 1 ∧ d i t ∈ region}) ∧
  (∀ i t, t ∈ Icc (0:ℝ) 1 → d i t ∈ region → deriv (d i) t ≠ 0) ∧
  (∀ i j, i ≠ j → ∀ z, ArcMeeting c i j z →
    (c i z.1 ∈ region →
      ∃! y, ArcMeeting d i j y ∧ d i y.1 ∈ region) ∧
    (c i z.1 ∉ region →
      ∀ y, ArcMeeting d i j y → d i y.1 ∉ region)) ∧
  (∀ i j, i ≠ j → ∀ z, ArcMeeting d i j z → d i z.1 ∈ region →
    ∀ r : ℝ, deriv (d i) z.1 ≠ r • deriv (d j) z.2)

theorem drawing_of_localReplacement {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
    {c d : Fin m → ℝ → P30} {region : Set P30}
    (drawing : drawing30 p a b c) (replacement : LocalReplacement p c d region) :
    drawing30 p a b d := by
  rcases drawing with ⟨hp, hab, hins, oldArc, oldPair⟩
  rcases replacement with ⟨noVertices, smooth, membership, agree, injectiveInside, regularInside,
    meetingsInside, transverseInside⟩
  have hzero : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have oldOutside (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (h : d i t ∉ region) :
      c i t ∉ region := fun hc => h ((membership i t ht).mp hc)
  refine ⟨hp,hab,hins,?_,?_⟩
  · intro i
    rcases oldArc i with ⟨oldZero,oldOne,_,oldInj,oldRegular,oldInterior⟩
    have nz : c i 0 ∉ region := oldZero ▸ noVertices (a i)
    have no : c i 1 ∉ region := oldOne ▸ noVertices (b i)
    refine ⟨(agree i 0 hzero nz).1.trans oldZero, (agree i 1 hone no).1.trans oldOne, smooth i,
      ?_,?_,?_⟩
    · intro t ht u hu htu
      by_cases h : d i t ∈ region
      · exact injectiveInside i ⟨ht,h⟩ ⟨hu,htu ▸ h⟩ htu
      · have hu' : d i u ∉ region := htu ▸ h
        exact oldInj ht hu ((agree i t ht (oldOutside i t ht h)).1.symm.trans
          (htu.trans (agree i u hu (oldOutside i u hu hu')).1))
    · intro t ht
      by_cases h : d i t ∈ region
      · exact regularInside i t ht h
      · rw [(agree i t ht (oldOutside i t ht h)).2]
        exact oldRegular t ht
    · intro t ht v h
      have hOut : d i t ∉ region := h ▸ noVertices v
      have hmem : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
      exact oldInterior t ht v ((agree i t hmem (oldOutside i t hmem hOut)).1.symm.trans h)
  · intro i j hij
    obtain ⟨⟨z,hz,huniq⟩, oldTransverse⟩ := oldPair i j hij
    have compareOutside (y : ℝ × ℝ) (hy : ArcMeeting d i j y) (hout : d i y.1 ∉ region) :
        ArcMeeting c i j y := by
      have hyout : d j y.2 ∉ region := hy.2.2 ▸ hout
      exact ⟨hy.1,hy.2.1,
        ((agree i y.1 hy.1 (oldOutside i y.1 hy.1 hout)).1.symm.trans hy.2.2).trans
          (agree j y.2 hy.2.1 (oldOutside j y.2 hy.2.1 hyout)).1⟩
    refine ⟨?_, ?_⟩
    · by_cases h : c i z.1 ∈ region
      · obtain ⟨y,hy,hyuniq⟩ := (meetingsInside i j hij z hz).1 h
        refine ⟨y,hy.1,fun q hq => hyuniq q ⟨hq,?_⟩⟩
        by_contra hn
        have he : q = z := huniq q (compareOutside q hq hn)
        subst q
        exact hn ((membership i z.1 hz.1).mp h)
      · have hj : c j z.2 ∉ region := hz.2.2 ▸ h
        have hdi := (agree i z.1 hz.1 h).1
        have hdj := (agree j z.2 hz.2.1 hj).1
        refine ⟨z,⟨hz.1,hz.2.1,hdi.trans (hz.2.2.trans hdj.symm)⟩,fun y hy => ?_⟩
        exact huniq y (compareOutside y hy ((meetingsInside i j hij z hz).2 h y hy))
    · intro t ht u hu hmeet r
      have hnew : ArcMeeting d i j (t,u) := ⟨ht,hu,hmeet⟩
      by_cases h : d i t ∈ region
      · exact transverseInside i j hij (t,u) hnew h r
      · have hj : d j u ∉ region := hmeet ▸ h
        have ho := compareOutside (t,u) hnew h
        rw [(agree i t ht (oldOutside i t ht h)).2,
          (agree j u hu (oldOutside j u hu hj)).2]
        exact oldTransverse t ht u hu ho.2.2 r

end ConwayThrackle
