import CrossingCharts

namespace ConwayThrackle

open Set Metric

theorem eventPoints_finite {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
    {c : Fin m → ℝ → P30} (draw : drawing30 p a b c) : (eventPoints p c).Finite := by
  classical
  let mark (i j : Fin m) : ℝ × ℝ :=
    if ne : i ≠ j then Classical.choose (draw.2.2.2.2 i j ne).1 else (0,0)
  let positions (ij : Fin m × Fin m) := c ij.1 (mark ij.1 ij.2).1
  apply ((finite_range p).union (finite_range positions)).subset
  rintro q (vertex | ⟨i,j,t,u,ne,ht,hu,hi,hj⟩)
  · exact Or.inl vertex
  · have mark_eq : (t,u) = mark i j := by
      rw [show mark i j = Classical.choose (draw.2.2.2.2 i j ne).1 by simp [mark,ne]]
      exact (Classical.choose_spec (draw.2.2.2.2 i j ne).1).2 _ ⟨ht,hu,hi.trans hj.symm⟩
    exact Or.inr ⟨(i,j), (congrArg (c i) (congrArg Prod.fst mark_eq)).symm.trans hi⟩

theorem resolve_interior_triples_of_nonvertical {n m : ℕ} {p : Fin n → P30}
    {a b : Fin m → Fin n} {c : Fin m → ℝ → P30} (draw : drawing30 p a b c)
    (horizontal : ∀ i j, i ≠ j → ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      c i t = c j u → (deriv (c i) t).1 ≠ 0) :
    ∃ d, drawing30 p a b d ∧ ∀ x ∉ range p, ¬ TripleAt d x := by
  classical
  let F := eventPoints p c
  have finiteF : F.Finite := eventPoints_finite draw
  let C := {x | TripleAt c x ∧ x ∉ range p}
  have Csub : C ⊆ F := by
    rintro x ⟨⟨i,j,k,t,u,v,hij,_,_,ht,hu,_,hi,hj,_⟩,_⟩
    exact Or.inr ⟨i,j,t,u,hij,ht,hu,hi,hj⟩
  let _ : Fintype ↥C := (finiteF.subset Csub).fintype
  have smooth (i : Fin m) := (draw.2.2.2.1 i).2.2.1
  obtain ⟨r,hr,_,_,disjoint⟩ :=
    disjoint_isolating_disks p c (fun i => (smooth i).continuous)
      F finiteF (fun _ _ => univ) (fun _ _ => isOpen_univ)
      (fun _ _ _ _ _ => mem_univ _)
  let toF (x : C) : F := ⟨x,Csub x.property⟩
  have hlocal (x : C) :
      ∃ d region, (x : P30) ∈ region ∧ region ⊆ ball x.val (r (toF x)) ∧
        LocalReplacement p c d region ∧ ∀ y ∈ region, ¬ TripleAt d y := by
    refine resolve_isolated_crossing draw x.property.2 ?_ (hr (toF x)) ?_
    · intro i t ht hi
      obtain ⟨j,k,l,u,v,w,hjk,_,_,hu,hv,_,hj,hk,_⟩ := x.property.1
      by_cases h : i = j
      · subst j
        exact horizontal i k hjk t ht v hv (hi.trans hk.symm)
      · exact horizontal i j h t ht u hu (hi.trans hj.symm)
    · intro y hy hyball
      by_contra hne
      have hne' : (⟨y,hy⟩ : F) ≠ toF x := fun h => hne (congrArg Subtype.val h)
      exact Set.disjoint_left.mp (disjoint ⟨y,hy⟩ (toF x) hne')
        (mem_ball_self (hr ⟨y,hy⟩)) hyball
  choose patches regions contains small replacement noTriple using hlocal
  have dreg (x y : C) (h : x ≠ y) : Disjoint (regions x) (regions y) :=
    (disjoint (toF x) (toF y) (fun he => h (Subtype.ext (congrArg (fun z : F => z.val) he)))).mono
      (small x) (small y)
  refine ⟨combinedCurves c patches,
    drawing_of_localReplacement draw (combinedCurves_localReplacement smooth replacement dreg), ?_⟩
  apply combinedCurves_noTriple_on smooth replacement dreg _ noTriple
  intro x hx htx
  exact mem_iUnion.mpr ⟨⟨x,htx,hx⟩, contains ⟨x,htx,hx⟩⟩

theorem drawing_can_avoid_interior_triples {n m : ℕ} {p : Fin n → P30}
    {a b : Fin m → Fin n} {c : Fin m → ℝ → P30} (draw : drawing30 p a b c) :
    ∃ p' d, drawing30 p' a b d ∧ ∀ x ∉ range p', ¬ TripleAt d x := by
  obtain ⟨s, sheared, _, h⟩ := drawing_exists_generic_shear draw
  have nh (i j : Fin m) (ne : i ≠ j) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (eq : shear s (c i t) = shear s (c j u)) :=
    h i j ne t ht u hu (shear_injective s eq)
  obtain ⟨d, hd, ht⟩ := resolve_interior_triples_of_nonvertical sheared nh
  exact ⟨shear s ∘ p,d,hd,ht⟩

end ConwayThrackle
