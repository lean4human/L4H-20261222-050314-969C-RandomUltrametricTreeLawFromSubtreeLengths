import Target

open Classical

namespace TripleSpan

private theorem reachable_endpoint_of_walk {V : Type*} {G : SimpleGraph V}
    (u v : V) {x z : V} (p : G.Walk x z)
    (hz : (G.deleteEdges {s(u, v)}).Reachable z u ∨ (G.deleteEdges {s(u, v)}).Reachable z v) :
    (G.deleteEdges {s(u, v)}).Reachable x u ∨ (G.deleteEdges {s(u, v)}).Reachable x v := by
  induction p with
  | nil => exact hz
  | @cons x y _ hxy _ ih =>
    by_cases he : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
      · subst x
        exact Or.inl SimpleGraph.Reachable.rfl
      · subst x
        exact Or.inr SimpleGraph.Reachable.rfl
    · have h : (G.deleteEdges {s(u, v)}).Adj x y :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩
      exact (ih hz).elim (fun hy => Or.inl (h.reachable.trans hy))
        (fun hy => Or.inr (h.reachable.trans hy))

private theorem reachable_pair_of_three {V : Type*} {G : SimpleGraph V}
    (hG : G.Preconnected) (e : Sym2 V) (a b c : V) :
    (G.deleteEdges {e}).Reachable a b ∨ (G.deleteEdges {e}).Reachable a c ∨
      (G.deleteEdges {e}).Reachable b c := by
  induction e with
  | h u v =>
    obtain ⟨pa⟩ := hG a u
    obtain ⟨pb⟩ := hG b u
    obtain ⟨pc⟩ := hG c u
    have ha := reachable_endpoint_of_walk u v pa (Or.inl SimpleGraph.Reachable.rfl)
    have hb := reachable_endpoint_of_walk u v pb (Or.inl SimpleGraph.Reachable.rfl)
    have hc := reachable_endpoint_of_walk u v pc (Or.inl SimpleGraph.Reachable.rfl)
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact Or.inl (ha.trans hb.symm)
      · exact hc.elim (fun hc => Or.inr (Or.inl (ha.trans hc.symm)))
          (fun hc => Or.inr (Or.inr (hb.trans hc.symm)))
    · rcases hb with hb | hb
      · exact hc.elim (fun hc => Or.inr (Or.inr (hb.trans hc.symm)))
          (fun hc => Or.inr (Or.inl (ha.trans hc.symm)))
      · exact Or.inl (ha.trans hb.symm)

private theorem pair_split {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a b : V) :
    (∃ x ∈ ({a, b} : Finset V), ∃ y ∈ ({a, b} : Finset V), ¬ G.Reachable x y) ↔
      ¬ G.Reachable a b := by
  classical
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩ hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy SimpleGraph.Reachable.rfl
    · exact hxy hab
    · exact hxy hab.symm
    · exact hxy SimpleGraph.Reachable.rfl
  · intro h
    exact ⟨a, by simp, b, by simp, h⟩

private theorem triple_split {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a b c : V) :
    (∃ x ∈ ({a, b, c} : Finset V), ∃ y ∈ ({a, b, c} : Finset V), ¬ G.Reachable x y) ↔
      ¬ G.Reachable a b ∨ ¬ G.Reachable a c ∨ ¬ G.Reachable b c := by
  classical
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy SimpleGraph.Reachable.rfl).elim
    · exact Or.inl hxy
    · exact Or.inr (Or.inl hxy)
    · exact Or.inl (fun h => hxy h.symm)
    · exact (hxy SimpleGraph.Reachable.rfl).elim
    · exact Or.inr (Or.inr hxy)
    · exact Or.inr (Or.inl (fun h => hxy h.symm))
    · exact Or.inr (Or.inr (fun h => hxy h.symm))
    · exact (hxy SimpleGraph.Reachable.rfl).elim
  · rintro (h | h | h)
    · exact ⟨a, by simp, b, by simp, h⟩
    · exact ⟨a, by simp, c, by simp, h⟩
    · exact ⟨b, by simp, c, by simp, h⟩

/-- Twice the length of the span of three vertices is the sum of the three
pairwise span lengths. Each separating edge occurs in exactly two pairs. -/
theorem twice_spanLength_triple {m : ℕ} (G : SimpleGraph (Fin m))
    (hG : G.Preconnected) (len : Sym2 (Fin m) → ℝ) (a b c : Fin m) :
    2 * spanLength G len {a, b, c} =
      spanLength G len {a, b} + spanLength G len {a, c} + spanLength G len {b, c} := by
  classical
  simp only [spanLength, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ G.edgeSet
  · simp only [he, true_and]
    simp only [triple_split, pair_split]
    have hd := reachable_pair_of_three hG e a b c
    by_cases h₁ : (G.deleteEdges {e}).Reachable a b <;>
      by_cases h₂ : (G.deleteEdges {e}).Reachable a c <;>
      by_cases h₃ : (G.deleteEdges {e}).Reachable b c
    · simp [h₁,h₂,h₃]
    · exact (h₃ (h₁.symm.trans h₂)).elim
    · exact (h₂ (h₁.trans h₃)).elim
    · simp [h₁,h₂,h₃,two_mul]
    · exact (h₁ (h₂.trans h₃.symm)).elim
    · simp [h₁,h₂,h₃,two_mul]
    · simp [h₁,h₂,h₃,two_mul]
    · exact (hd.elim h₁ (fun h => h.elim h₂ h₃)).elim
  · simp [he]

/-- The two-coordinate span after the first two listed vertices. -/
theorem spanAfter_two {m n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin m))
    (len : Sym2 (Fin m) → ℝ) (f : Fin n → Fin m) :
    spanAfter G len f 2 = spanLength G len {f ⟨0, by omega⟩, f ⟨1, by omega⟩} := by
  classical
  unfold spanAfter
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val = 0
    · exact Or.inl (congrArg f (Fin.ext h))
    · exact Or.inr (congrArg f (Fin.ext (by change i.val = 1; omega)))
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, by change 0 < 2; decide, rfl⟩
    · exact ⟨⟨1, by omega⟩, by change 1 < 2; decide, rfl⟩

/-- The three-coordinate span after the first three listed vertices. -/
theorem spanAfter_three {m n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin m))
    (len : Sym2 (Fin m) → ℝ) (f : Fin n → Fin m) :
    spanAfter G len f 3 =
      spanLength G len {f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩} := by
  classical
  unfold spanAfter
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val = 0
    · exact Or.inl (congrArg f (Fin.ext h))
    · by_cases h' : i.val = 1
      · exact Or.inr (Or.inl (congrArg f (Fin.ext h')))
      · exact Or.inr (Or.inr (congrArg f (Fin.ext (by change i.val = 2; omega))))
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, by omega⟩, by change 0 < 3; decide, rfl⟩
    · exact ⟨⟨1, by omega⟩, by change 1 < 3; decide, rfl⟩
    · exact ⟨⟨2, by omega⟩, by change 2 < 3; decide, rfl⟩

/-- The first three span length determines the sum of the three possible
first-pair span lengths in the frozen record model. -/
theorem twice_record_three {m n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin m)) (hG : G.Preconnected)
    (len : Sym2 (Fin m) → ℝ) (f : Fin n → Fin m) :
    2 * recordVector G len f ⟨1, by omega⟩ =
      recordVector G len f ⟨0, by omega⟩ +
      spanLength G len {f ⟨0, by omega⟩, f ⟨2, by omega⟩} +
      spanLength G len {f ⟨1, by omega⟩, f ⟨2, by omega⟩} := by
  change 2 * spanAfter G len f 3 =
      spanAfter G len f 2 + _ + _
  rw [spanAfter_two hn, spanAfter_three hn]
  exact twice_spanLength_triple G hG len _ _ _

/-- In a tree a positive-length edge on the unique path between distinct
vertices contributes to their span. -/
theorem spanLength_pair_pos {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.IsTree)
    (len : Sym2 (Fin m) → ℝ) (hpos : ∀ e ∈ G.edgeSet, 0 < len e)
    {a b : Fin m} (hab : a ≠ b) : 0 < spanLength G len {a, b} := by
  classical
  obtain ⟨p, hp, huniq⟩ := hG.existsUnique_path a b
  have hn : p.edges ≠ [] := fun h => SimpleGraph.Walk.not_nil_of_ne hab
    (SimpleGraph.Walk.edges_eq_nil.mp h)
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p.edges hn
  have hem := p.edges_subset_edgeSet he
  have hsplit : ¬ (G.deleteEdges {e}).Reachable a b := by
    intro hr
    let q := hr.some.toPath
    have hle : G.deleteEdges {e} ≤ G := SimpleGraph.deleteEdges_le _
    have eq := huniq (q.val.mapLe hle) (q.isPath.mapLe hle)
    have hqe : e ∈ q.val.edges := by
      rw [← SimpleGraph.Walk.edges_mapLe_eq_edges hle q.val, eq]
      exact he
    have hmem := q.val.edges_subset_edgeSet hqe
    simp [SimpleGraph.edgeSet_deleteEdges] at hmem
  unfold spanLength
  apply Finset.sum_pos
  · intro i hi
    exact hpos i (Finset.mem_filter.mp hi).2.1
  · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hem,
        a, by simp, b, by simp, hsplit⟩⟩

/-- For an injective listing, the three-vertex span is positive. -/
theorem record_three_pos {m n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin m))
    (hG : G.IsTree) (len : Sym2 (Fin m) → ℝ) (hpos : ∀ e ∈ G.edgeSet, 0 < len e)
    {f : Fin n → Fin m} (hf : Function.Injective f) :
    0 < recordVector G len f ⟨1, by omega⟩ := by
  have hp (i j : Fin n) (h : i ≠ j) :
      0 < spanLength G len {f i, f j} :=
    spanLength_pair_pos G hG len hpos (fun eq => h (hf eq))
  have h01 := hp ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro e; cases e)
  have h02 := hp ⟨0, by omega⟩ ⟨2, by omega⟩ (by intro e; cases e)
  have h12 := hp ⟨1, by omega⟩ ⟨2, by omega⟩ (by intro e; cases e)
  have hsum := twice_record_three hn G hG.connected.preconnected len f
  have he : recordVector G len f ⟨0, by omega⟩ =
      spanLength G len {f ⟨0, by omega⟩, f ⟨1, by omega⟩} := spanAfter_two hn G len f
  rw [he] at hsum
  linarith

end TripleSpan

#print axioms TripleSpan.twice_spanLength_triple
#print axioms TripleSpan.twice_record_three
#print axioms TripleSpan.record_three_pos
