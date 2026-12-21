import Replacement
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace ConwayThrackle

open Set
open scoped BigOperators

def combinedCurves {κ : Type*} [Fintype κ] {m : ℕ}
    (c : Fin m → ℝ → P30) (d : κ → Fin m → ℝ → P30) (i : Fin m) (t : ℝ) : P30 :=
  c i t + ∑ k, (d k i t - c i t)

theorem combinedCurves_smooth {κ : Type*} [Fintype κ] {m : ℕ}
    {c : Fin m → ℝ → P30} {d : κ → Fin m → ℝ → P30} (i : Fin m)
    (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (c i))
    (hd : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d k i)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (combinedCurves c d i) :=
  hc.add (ContDiff.sum fun k _ => (hd k).sub hc)

theorem combinedCurves_jet {κ : Type*} [Fintype κ] {m : ℕ}
    {c : Fin m → ℝ → P30} {d : κ → Fin m → ℝ → P30} (i : Fin m) (t : ℝ)
    (hc : DifferentiableAt ℝ (c i) t) (hd : ∀ k, DifferentiableAt ℝ (d k i) t) :
    deriv (combinedCurves c d i) t = deriv (c i) t + ∑ k, (deriv (d k i) t - deriv (c i) t) := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (hd k).hasDerivAt.sub hc.hasDerivAt)
  exact (hc.hasDerivAt.add hsum).deriv

theorem combinedCurves_eq_of_outside {κ : Type*} [Fintype κ] {n m : ℕ}
    {p : Fin n → P30} {c : Fin m → ℝ → P30} {d : κ → Fin m → ℝ → P30}
    {regions : κ → Set P30} (localPatch : ∀ k, LocalReplacement p c (d k) (regions k))
    (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hc : DifferentiableAt ℝ (c i) t) (hout : ∀ k, c i t ∉ regions k) :
    combinedCurves c d i t = c i t ∧ deriv (combinedCurves c d i) t = deriv (c i) t := by
  have agree (k : κ) := (localPatch k).2.2.2.1 i t ht (hout k)
  have hd (k : κ) := ((localPatch k).2.1 i).differentiable (by simp) t
  constructor
  · simp [combinedCurves, (agree _).1]
  · rw [combinedCurves_jet i t hc hd]
    simp [(agree _).2]

theorem combinedCurves_eq_of_inside {κ : Type*} [Fintype κ] {n m : ℕ}
    {p : Fin n → P30} {c : Fin m → ℝ → P30} {d : κ → Fin m → ℝ → P30}
    {regions : κ → Set P30} (localPatch : ∀ k, LocalReplacement p c (d k) (regions k))
    (disjoint : ∀ x y, x ≠ y → Disjoint (regions x) (regions y))
    (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hc : DifferentiableAt ℝ (c i) t)
    (k : κ) (hin : c i t ∈ regions k) :
    combinedCurves c d i t = d k i t ∧ deriv (combinedCurves c d i) t = deriv (d k i) t := by
  classical
  have hout (j : κ) (hj : j ≠ k) : c i t ∉ regions j :=
    fun hm => Set.disjoint_left.mp (disjoint j k hj) hm hin
  have agree (j : κ) (hj : j ≠ k) := (localPatch j).2.2.2.1 i t ht (hout j hj)
  have hd (j : κ) := ((localPatch j).2.1 i).differentiable (by simp) t
  constructor
  · unfold combinedCurves
    rw [Finset.sum_eq_single k]
    · abel
    · intro j _ hj
      rw [(agree j hj).1, sub_self]
    · simp
  · rw [combinedCurves_jet i t hc hd, Finset.sum_eq_single k]
    · abel
    · intro j _ hj
      rw [(agree j hj).2, sub_self]
    · simp

theorem combinedCurves_localReplacement {κ : Type*} [Fintype κ] {n m : ℕ}
    {p : Fin n → P30} {c : Fin m → ℝ → P30} {d : κ → Fin m → ℝ → P30}
    {regions : κ → Set P30}
    (smooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (c i))
    (localPatch : ∀ k, LocalReplacement p c (d k) (regions k))
    (disjoint : ∀ x y, x ≠ y → Disjoint (regions x) (regions y)) :
    LocalReplacement p c (combinedCurves c d) (⋃ k, regions k) := by
  let w := combinedCurves c d
  have hd (i : Fin m) (t : ℝ) := (smooth i).differentiable (by simp) t
  have inside (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (k : κ)
      (h : c i t ∈ regions k) : w i t = d k i t ∧ deriv (w i) t = deriv (d k i) t :=
    combinedCurves_eq_of_inside localPatch disjoint i t ht (hd i t) k h
  have outside (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (h : c i t ∉ ⋃ k, regions k) : w i t = c i t ∧ deriv (w i) t = deriv (c i) t :=
    combinedCurves_eq_of_outside localPatch i t ht (hd i t)
      (fun k hk => h (mem_iUnion.mpr ⟨k,hk⟩))
  have memPatch (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (k : κ) :
      c i t ∈ regions k ↔ w i t ∈ regions k := by
    constructor
    · intro h
      rw [(inside i t ht k h).1]
      exact ((localPatch k).2.2.1 i t ht).mp h
    · intro h
      by_cases hAny : c i t ∈ ⋃ j, regions j
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hAny
        have hwj : w i t ∈ regions j := by
          rw [(inside i t ht j hj).1]
          exact ((localPatch j).2.2.1 i t ht).mp hj
        by_cases hjk : j = k
        · exact hjk ▸ hj
        · exact (Set.disjoint_left.mp (disjoint j k hjk) hwj h).elim
      · rw [(outside i t ht hAny).1] at h
        exact h
  have meetings (i j : Fin m) (z : ℝ × ℝ) (k : κ) :
      (ArcMeeting w i j z ∧ w i z.1 ∈ regions k) ↔
      (ArcMeeting (d k) i j z ∧ d k i z.1 ∈ regions k) := by
    constructor
    · rintro ⟨⟨ht,hu,he⟩, hin⟩
      have hj := he ▸ hin
      have hi' := (memPatch i z.1 ht k).mpr hin
      have hj' := (memPatch j z.2 hu k).mpr hj
      have eqi := (inside i z.1 ht k hi').1
      have eqj := (inside j z.2 hu k hj').1
      exact ⟨⟨ht, hu, eqi.symm.trans (he.trans eqj)⟩, eqi ▸ hin⟩
    · rintro ⟨⟨ht,hu,he⟩, hin⟩
      have hj := he ▸ hin
      have hi' := ((localPatch k).2.2.1 i z.1 ht).mpr hin
      have hj' := ((localPatch k).2.2.1 j z.2 hu).mpr hj
      have eqi := (inside i z.1 ht k hi').1
      have eqj := (inside j z.2 hu k hj').1
      exact ⟨⟨ht, hu, eqi.trans (he.trans eqj.symm)⟩, eqi.symm ▸ hin⟩
  refine ⟨?_, ?_, ?_, outside, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨k, hk⟩ := mem_iUnion.mp hv
    exact (localPatch k).1 v hk
  · exact fun i => combinedCurves_smooth i (smooth i) (fun k => (localPatch k).2.1 i)
  · intro i t ht
    simp only [mem_iUnion]
    exact exists_congr (memPatch i t ht)
  · intro i t ht u hu he
    change w i t = w i u at he
    obtain ⟨k, hk⟩ := mem_iUnion.mp ht.2
    have hku : w i u ∈ regions k := he ▸ hk
    have eqt := (inside i t ht.1 k ((memPatch i t ht.1 k).mpr hk)).1
    have equ := (inside i u hu.1 k ((memPatch i u hu.1 k).mpr hku)).1
    exact (localPatch k).2.2.2.2.1 i
      ⟨ht.1, eqt ▸ hk⟩ ⟨hu.1, equ ▸ hku⟩ (eqt.symm.trans (he.trans equ))
  · intro i t ht hin
    obtain ⟨k, hk⟩ := mem_iUnion.mp hin
    obtain ⟨eqt, hder⟩ := inside i t ht k ((memPatch i t ht k).mpr hk)
    rw [hder]
    exact (localPatch k).2.2.2.2.2.1 i t ht (eqt ▸ hk)
  · intro i j hij z hz
    constructor
    · intro hin
      obtain ⟨k, hk⟩ := mem_iUnion.mp hin
      obtain ⟨y, hy, huniq⟩ := ((localPatch k).2.2.2.2.2.2.1 i j hij z hz).1 hk
      have hyd := (meetings i j y k).mpr hy
      refine ⟨y, ⟨hyd.1, mem_iUnion.mpr ⟨k,hyd.2⟩⟩, ?_⟩
      rintro x ⟨hx, hxin⟩
      obtain ⟨r, hr⟩ := mem_iUnion.mp hxin
      have hxr := (meetings i j x r).mp ⟨hx,hr⟩
      have hz_r : c i z.1 ∈ regions r := by
        by_contra h
        exact (((localPatch r).2.2.2.2.2.2.1 i j hij z hz).2 h x hxr.1) hxr.2
      have hrk : r = k := by
        by_contra hn
        exact Set.disjoint_left.mp (disjoint r k hn) hz_r hk
      subst r
      exact huniq x hxr
    · intro hout y hy hin
      obtain ⟨k, hk⟩ := mem_iUnion.mp hin
      have hyr := (meetings i j y k).mp ⟨hy,hk⟩
      exact (((localPatch k).2.2.2.2.2.2.1 i j hij z hz).2
        (fun he => hout (mem_iUnion.mpr ⟨k,he⟩)) y hyr.1) hyr.2
  · intro i j hij z hz hin r
    obtain ⟨k, hk⟩ := mem_iUnion.mp hin
    have hdloc := (meetings i j z k).mp ⟨hz,hk⟩
    have hkj := hz.2.2 ▸ hk
    rw [(inside i z.1 hz.1 k ((memPatch i z.1 hz.1 k).mpr hk)).2,
      (inside j z.2 hz.2.1 k ((memPatch j z.2 hz.2.1 k).mpr hkj)).2]
    exact (localPatch k).2.2.2.2.2.2.2 i j hij z hdloc.1 hdloc.2 r

def TripleAt {m : ℕ} (c : Fin m → ℝ → P30) (q : P30) : Prop :=
  ∃ (i j k : Fin m) (t u v : ℝ), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    t ∈ Icc (0:ℝ) 1 ∧ u ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧
    c i t = q ∧ c j u = q ∧ c k v = q

theorem combinedCurves_noTriple_on {κ : Type*} [Fintype κ] {n m : ℕ}
    {p : Fin n → P30} {c : Fin m → ℝ → P30} {d : κ → Fin m → ℝ → P30}
    {regions : κ → Set P30} {avoid : Set P30}
    (smooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (c i))
    (localPatch : ∀ k, LocalReplacement p c (d k) (regions k))
    (disjoint : ∀ x y, x ≠ y → Disjoint (regions x) (regions y))
    (covers : ∀ q ∈ avoid, TripleAt c q → q ∈ ⋃ k, regions k)
    (resolved : ∀ k q, q ∈ regions k → ¬ TripleAt (d k) q) :
    ∀ q ∈ avoid, ¬ TripleAt (combinedCurves c d) q := by
  have all := combinedCurves_localReplacement smooth localPatch disjoint
  have hd (i : Fin m) (t : ℝ) := (smooth i).differentiable (by simp) t
  intro q hq
  rintro ⟨i,j,k,t,u,v,hij,hik,hjk,ht,hu,hv,eit,eju,ekv⟩
  by_cases hqreg : q ∈ ⋃ r, regions r
  · obtain ⟨r, hr⟩ := mem_iUnion.mp hqreg
    have localEq (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
        (he : combinedCurves c d i t = q) : d r i t = q := by
      have hUnion : c i t ∈ ⋃ s, regions s :=
        (all.2.2.1 i t ht).mpr (he.symm ▸ hqreg)
      obtain ⟨s, hs⟩ := mem_iUnion.mp hUnion
      have eqs := (combinedCurves_eq_of_inside localPatch disjoint i t ht (hd i t) s hs).1
      have hqs : q ∈ regions s := (eqs.symm.trans he) ▸ ((localPatch s).2.2.1 i t ht).mp hs
      have hrs : r = s := by
        by_contra h
        exact Set.disjoint_left.mp (disjoint r s h) hr hqs
      subst s
      exact eqs.symm.trans he
    exact resolved r q hr ⟨i,j,k,t,u,v,hij,hik,hjk,ht,hu,hv,
      localEq i t ht eit, localEq j u hu eju, localEq k v hv ekv⟩
  · have outside (i : Fin m) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
        (he : combinedCurves c d i t = q) : c i t = q := by
      have hout : c i t ∉ ⋃ s, regions s :=
        fun h => hqreg (he ▸ (all.2.2.1 i t ht).mp h)
      exact (all.2.2.2.1 i t ht hout).1.symm.trans he
    exact hqreg (covers q hq ⟨i,j,k,t,u,v,hij,hik,hjk,ht,hu,hv,
      outside i t ht eit, outside j u hu eju, outside k v hv ekv⟩)

end ConwayThrackle
