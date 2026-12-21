import GenericShear
import Mathlib.Topology.MetricSpace.ProperSpace

namespace ConwayThrackle

open Set Metric

theorem finite_circle_excluding_distinct_points {F : Set P30} (finiteF : F.Finite) (q : P30) :
    ∃ r > 0, ∀ y ∈ F, y ≠ q → y ∉ ball q r := by
  have hclosed : IsClosed (F \ {q}) := finiteF.sdiff.isClosed
  have hq : q ∈ (F \ {q})ᶜ := by simp
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl q hq
  exact ⟨r,hr,fun y hy hne hyball => hsub hyball ⟨hy,hne⟩⟩

theorem crossing_parameters_interior {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
    {c : Fin m → ℝ → P30} (drawing : drawing30 p a b c)
    {q : P30} (notVertex : q ∉ range p) {i : Fin m}
    (hit : ∃ t ∈ Icc (0:ℝ) 1, c i t = q) :
    ∃! t, t ∈ Ioo (0:ℝ) 1 ∧ c i t = q := by
  obtain ⟨t, ht, he⟩ := hit
  obtain ⟨hzero, hone, _, hinj, _, _⟩ := drawing.2.2.2.1 i
  have hnz : t ≠ 0 := by
    intro h
    subst t
    exact notVertex ⟨a i, hzero.symm.trans he⟩
  have hno : t ≠ 1 := by
    intro h
    subst t
    exact notVertex ⟨b i, hone.symm.trans he⟩
  refine ⟨t, ⟨⟨lt_of_le_of_ne ht.1 hnz.symm,lt_of_le_of_ne ht.2 hno⟩,he⟩, ?_⟩
  intro u hu
  exact hinj (Ioo_subset_Icc_self hu.1) ht (hu.2.trans he.symm)

theorem isolate_point_of_finite_arc_family {n m : ℕ} (p : Fin n → P30) (c : Fin m → ℝ → P30)
    (smooth : ∀ i, Continuous (c i)) (x : P30) (W : Fin m → Set ℝ)
    (openW : ∀ i, IsOpen (W i))
    (captures : ∀ i t, t ∈ Icc (0:ℝ) 1 → c i t = x → t ∈ W i) :
    ∃ r > 0, (∀ v, p v ≠ x → p v ∉ ball x r) ∧
      ∀ i t, t ∈ Icc (0:ℝ) 1 → c i t ∈ ball x r → t ∈ W i := by
  let tails := ⋃ i, c i '' (Icc (0:ℝ) 1 \ W i)
  let vertices := Set.range p \ {x}
  have hT : IsCompact tails := isCompact_iUnion fun i =>
    (isCompact_Icc.diff (openW i)).image (smooth i)
  have hV : IsCompact vertices := (Set.finite_range p).sdiff.isCompact
  have hclosed : IsClosed (tails ∪ vertices) := (hT.union hV).isClosed
  have hx : x ∈ (tails ∪ vertices)ᶜ := by
    rintro (h | h)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      obtain ⟨t, ht, heq⟩ := hi
      exact ht.2 (captures i t ht.1 heq)
    · exact h.2 (Set.mem_singleton x)
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hx
  refine ⟨r,hr,?_,?_⟩
  · intro v hv hb
    exact hrsub hb (Or.inr ⟨Set.mem_range_self _, hv⟩)
  · intro i t ht hb
    by_contra hn
    have htail : c i t ∈ tails := Set.mem_iUnion.mpr ⟨i,t,⟨ht,hn⟩,rfl⟩
    exact hrsub hb (Or.inl htail)

theorem isolate_drawing_location {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
    {c : Fin m → ℝ → P30} (drawing : drawing30 p a b c) (x : P30)
    (W : Fin m → Set ℝ) (openW : ∀ i, IsOpen (W i))
    (captures : ∀ i t, t ∈ Icc (0:ℝ) 1 → c i t = x → t ∈ W i) :
    ∃ r > 0, (∀ v, p v ≠ x → p v ∉ ball x r) ∧
      ∀ i t, t ∈ Icc (0:ℝ) 1 → c i t ∈ ball x r → t ∈ W i :=
  isolate_point_of_finite_arc_family p c (fun i => (drawing.2.2.2.1 i).2.2.1.continuous)
    x W openW captures

theorem disjoint_isolating_disks {n m : ℕ} (p : Fin n → P30) (c : Fin m → ℝ → P30)
    (smooth : ∀ i, Continuous (c i)) (F : Set P30) (finiteF : F.Finite)
    (W : F → Fin m → Set ℝ) (openW : ∀ x i, IsOpen (W x i))
    (captures : ∀ (x : F) i t, t ∈ Icc (0:ℝ) 1 → c i t = x.val → t ∈ W x i) :
    ∃ radius : F → ℝ,
      (∀ x, 0 < radius x) ∧
      (∀ x v, p v ≠ x.val → p v ∉ ball x.val (radius x)) ∧
      (∀ x i t, t ∈ Icc (0:ℝ) 1 → c i t ∈ ball x.val (radius x) → t ∈ W x i) ∧
      ∀ x y, x ≠ y → Disjoint (ball x.val (radius x)) (ball y.val (radius y)) := by
  classical
  have isolated (x : F) :
      ∃ r > 0, (∀ v, p v ≠ x.val → p v ∉ ball x.val r) ∧
        ∀ i t, t ∈ Icc (0:ℝ) 1 → c i t ∈ ball x.val r → t ∈ W x i :=
    isolate_point_of_finite_arc_family p c smooth x.val (W x) (openW x) (captures x)
  have near (x : F) : ∃ e > 0, ball x.val e ⊆ (F \ {x.val})ᶜ := by
    have hc : IsClosed (F \ {x.val}) := finiteF.sdiff.isClosed
    exact Metric.isOpen_iff.mp hc.isOpen_compl _ (by simp)
  choose r hpos hvertices hwindow using isolated
  choose e hepos hsep using near
  let radius (x : F) := min (r x) (e x / 2)
  have hsmall (x : F) : ball x.val (radius x) ⊆ ball x.val (r x) :=
    ball_subset_ball (min_le_left _ _)
  refine ⟨radius, fun x => lt_min (hpos x) (by linarith [hepos x]),
    fun x v hne hv => hvertices x v hne (hsmall x hv),
    fun x i t ht hb => hwindow x i t ht (hsmall x hb), ?_⟩
  intro x y hxy
  apply Set.disjoint_left.mpr
  intro z hx hy
  have hv (u v : F) (hne : u ≠ v) : e u ≤ dist v.val u.val := by
    by_contra! h
    have hh := hsep u (Metric.mem_ball.mpr h)
    exact hh ⟨v.property, fun he => hne (Subtype.ext he.symm)⟩
  have h₁ := Metric.mem_ball.mp hx
  have h₂ := Metric.mem_ball.mp hy
  have htri := dist_triangle_right x.val y.val z
  have hx' : radius x ≤ e x/2 := min_le_right _ _
  have hy' : radius y ≤ e y/2 := min_le_right _ _
  rw [dist_comm x.val z, dist_comm y.val z] at htri
  have hEx := hv x y hxy
  have hEy := hv y x hxy.symm
  rw [dist_comm y.val x.val] at hEx
  linarith

end ConwayThrackle
