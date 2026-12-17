import Target

theorem Omino.tr_tr (d e : Cell37) (s : Shape37) :
    translate37 d (translate37 e s) = translate37 (e.1 + d.1, e.2 + d.2) s := by
  unfold translate37
  rw [Finset.image_image]
  congr 1
  funext p
  simp only [Function.comp, move37]
  ext <;> simp only <;> omega

theorem Omino.tr_zero (s : Shape37) : translate37 (0, 0) s = s := by
  unfold translate37
  have : move37 (0, 0) = id := by
    funext p
    simp [move37]
  rw [this, Finset.image_id]

theorem Omino.move_inj (d : Cell37) : Function.Injective (move37 d) := by
  rintro ⟨a, b⟩ ⟨x, y⟩ h
  simp only [move37, Prod.mk.injEq] at h
  ext <;> simp only <;> omega

theorem Omino.mem_move (d p : Cell37) (s : Shape37) :
    move37 d p ∈ translate37 d s ↔ p ∈ s :=
  (Omino.move_inj d).mem_finset_image

theorem Omino.card_tr (d : Cell37) (s : Shape37) : (translate37 d s).card = s.card :=
  Finset.card_image_of_injective s (Omino.move_inj d)

theorem Omino.low_tr (f : Cell37 → ℤ) (d : Cell37) (c : ℤ) (hf : ∀ p, f (move37 d p) = f p + c)
    (s : Shape37) (hs : s.Nonempty) : low37 f (translate37 d s) = low37 f s + c := by
  have ht : (translate37 d s).Nonempty := hs.image _
  unfold low37
  rw [dite_eq_left ht, dite_eq_left hs]
  apply le_antisymm
  · obtain ⟨p, hp, e⟩ := Finset.mem_image.mp ((s.image f).min'_mem (hs.image f))
    rw [← e, ← hf]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem f ((Omino.mem_move d p s).mpr hp))
  · apply Finset.le_min'
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [hf]
    have := Finset.min'_le (s.image f) (f p) (Finset.mem_image_of_mem f hp)
    omega

theorem Omino.norm_tr (d : Cell37) (s : Shape37) : norm37 (translate37 d s) = norm37 s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [norm37, translate37]
  · unfold norm37
    rw [Omino.tr_tr]
    unfold offset37
    rw [Omino.low_tr Prod.fst d d.1 (fun _ => rfl) s hs,
      Omino.low_tr Prod.snd d d.2 (fun _ => rfl) s hs]
    congr 1
    ext <;> simp only <;> omega

theorem Omino.norm_norm (s : Shape37) : norm37 (norm37 s) = norm37 s := Omino.norm_tr _ s

theorem Omino.norm_iff (s t : Shape37) : norm37 s = norm37 t ↔ ∃ d, translate37 d s = t := by
  constructor
  · intro h
    refine ⟨((offset37 s).1 + -(offset37 t).1, (offset37 s).2 + -(offset37 t).2), ?_⟩
    have h2 := congrArg (translate37 (-(offset37 t).1, -(offset37 t).2)) h
    unfold norm37 at h2
    rw [Omino.tr_tr, Omino.tr_tr] at h2
    have e : ((offset37 t).1 + -(offset37 t).1, (offset37 t).2 + -(offset37 t).2)
        = ((0, 0) : Cell37) := by ext <;> simp
    simp only at h2
    rw [e, Omino.tr_zero] at h2
    exact h2
  · rintro ⟨d, rfl⟩
    exact (Omino.norm_tr d s).symm

theorem Omino.near_move (d x y : Cell37) : move37 d y ∈ near37 (move37 d x) ↔ y ∈ near37 x := by
  obtain ⟨a, b⟩ := d
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [near37, move37, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

theorem Omino.linked_tr (d r : Cell37) (s : Shape37) (h : linked37 r s) :
    linked37 (move37 d r) (translate37 d s) := by
  refine ⟨(Omino.mem_move d r s).mpr h.1, ?_⟩
  rintro U hU ⟨w, hw, hzU⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  have key : ∀ p, p ∈ s.filter (fun p => move37 d p ∈ U) ↔ p ∈ s ∧ move37 d p ∈ U := by
    intro p
    exact Finset.mem_filter
  obtain ⟨x, hx, hxU, y, hy, hyU, hxy⟩ := h.2 (s.filter (fun p => move37 d p ∈ U))
    ((key r).mpr ⟨h.1, hU⟩) ⟨z, hz, fun hh => hzU ((key z).mp hh).2⟩
  exact ⟨move37 d x, (Omino.mem_move d x s).mpr hx, ((key x).mp hxU).2, move37 d y,
    (Omino.mem_move d y s).mpr hy, fun hh => hyU ((key y).mpr ⟨hy, hh⟩),
    (Omino.near_move d x y).mpr hxy⟩

theorem Omino.linked_insert (r x y : Cell37) (s : Shape37) (h : linked37 r s) (hx : x ∈ s)
    (hy : y ∈ near37 x) : linked37 r (insert y s) := by
  refine ⟨Finset.mem_insert_of_mem h.1, ?_⟩
  rintro U hU ⟨z, hz, hzU⟩
  by_cases hh : ∃ z ∈ s, z ∉ U
  · obtain ⟨a, ha, haU, b, hb, hbU, hab⟩ := h.2 U hU hh
    exact ⟨a, Finset.mem_insert_of_mem ha, haU, b, Finset.mem_insert_of_mem hb, hbU, hab⟩
  · have hall : ∀ w ∈ s, w ∈ U := fun w hw => by
      by_contra hwU
      exact hh ⟨w, hw, hwU⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨x, Finset.mem_insert_of_mem hx, hall x hx, z, Finset.mem_insert_self _ _, hzU, hy⟩
    · exact absurd (hall z hz) hzU

theorem Omino.mem_succ (k : ℕ) (c : Shape37) :
    c ∈ fixed37 (k + 1) ↔
      ∃ u ∈ fixed37 k, ∃ x ∈ u, ∃ y ∈ near37 x, y ∉ u ∧ norm37 (insert y u) = c := by
  simp only [fixed37, step37, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨u, hu, _, ⟨y, ⟨⟨x, hx, hy⟩, hn⟩, rfl⟩, e⟩
    exact ⟨u, hu, x, hx, y, hy, hn, e⟩
  · rintro ⟨u, hu, x, hx, y, hy, hn, e⟩
    exact ⟨u, hu, _, ⟨y, ⟨⟨x, hx, hy⟩, hn⟩, rfl⟩, e⟩

theorem Omino.norm_single (r : Cell37) : norm37 {r} = {(0, 0)} := by
  have h0 : norm37 {((0, 0) : Cell37)} = {(0, 0)} := by
    simp [norm37, translate37, offset37, low37, move37]
  have h1 : translate37 r {((0, 0) : Cell37)} = {r} := by
    simp [translate37, move37]
  rw [← h1, Omino.norm_tr, h0]

theorem Omino.sound (k : ℕ) : ∀ s ∈ fixed37 k,
    s.card = k + 1 ∧ (∃ r, linked37 r s) ∧ norm37 s = s := by
  induction k with
  | zero =>
    intro s hs
    obtain rfl : s = {(0, 0)} := by simpa [fixed37] using hs
    refine ⟨by simp, ⟨(0, 0), by simp, ?_⟩, Omino.norm_single _⟩
    rintro U hU ⟨z, hz, hzU⟩
    rw [Finset.mem_singleton] at hz
    exact absurd (hz ▸ hU) hzU
  | succ k ih =>
    intro s hs
    obtain ⟨u, hu, x, hx, y, hy, hn, rfl⟩ := (Omino.mem_succ k s).mp hs
    obtain ⟨hc, ⟨r, hr⟩, _⟩ := ih u hu
    refine ⟨?_, ⟨_, Omino.linked_tr _ r _ (Omino.linked_insert r x y u hr hx hy)⟩,
      Omino.norm_norm _⟩
    unfold norm37
    rw [Omino.card_tr, Finset.card_insert_of_notMem hn, hc]

theorem Omino.grow (s : Shape37) (r : Cell37) (hs : linked37 r s) : ∀ j, j + 1 ≤ s.card →
    ∃ u, norm37 u ∈ fixed37 j ∧ u ⊆ s ∧ r ∈ u ∧ u.card = j + 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨{r}, by simp [Omino.norm_single, fixed37],
      Finset.singleton_subset_iff.mpr hs.1, Finset.mem_singleton_self r, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨u, hu, hus, hru, hc⟩ := ih (by omega)
    have hex : ∃ z ∈ s, z ∉ u := by
      by_contra h
      have hsu : s ⊆ u := fun w hw => by
        by_contra hwu
        exact h ⟨w, hw, hwu⟩
      have := Finset.card_le_card hsu
      omega
    obtain ⟨x, _, hxu, y, hys, hyu, hy⟩ := hs.2 u hru hex
    refine ⟨insert y u, ?_, Finset.insert_subset hys hus, Finset.mem_insert_of_mem hru,
      by rw [Finset.card_insert_of_notMem hyu, hc]⟩
    refine (Omino.mem_succ j _).mpr ⟨norm37 u, hu, move37 (offset37 u) x,
      (Omino.mem_move _ x u).mpr hxu, move37 (offset37 u) y, (Omino.near_move _ x y).mpr hy,
      fun hh => hyu ((Omino.mem_move _ y u).mp hh), ?_⟩
    have : insert (move37 (offset37 u) y) (norm37 u) = translate37 (offset37 u) (insert y u) := by
      unfold norm37 translate37
      rw [Finset.image_insert]
    rw [this, Omino.norm_tr]

theorem Omino.complete (k : ℕ) (s : Shape37) (hc : s.card = k + 1) (h : ∃ r, linked37 r s) :
    norm37 s ∈ fixed37 k := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨u, hu, hus, _, huc⟩ := Omino.grow s r hr k hc.ge
  exact Finset.eq_of_subset_of_card_le hus (by omega) ▸ hu

theorem Omino.R_tr (d : Cell37) (s : Shape37) :
    R37 (translate37 d s) = translate37 (turn37 d) (R37 s) := by
  unfold R37 translate37
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext p
  simp only [Function.comp, move37, turn37]
  ext
  · simp only
    omega
  · simp only

theorem Omino.F_tr (d : Cell37) (s : Shape37) :
    F37 (translate37 d s) = translate37 (reflect37 d) (F37 s) := by
  unfold F37 translate37
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext p
  simp only [Function.comp, move37, reflect37]
  ext
  · simp only
    omega
  · simp only

theorem Omino.R_four (s : Shape37) : R37 (R37 (R37 (R37 s))) = s := by
  unfold R37
  rw [Finset.image_image, Finset.image_image, Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := s)]
  congr 1
  funext p
  simp [turn37]

theorem Omino.F_two (s : Shape37) : F37 (F37 s) = s := by
  unfold F37
  rw [Finset.image_image]
  have : reflect37 ∘ reflect37 = id := by
    funext p
    simp [reflect37]
  rw [this, Finset.image_id]

theorem Omino.F_R (s : Shape37) : F37 (R37 s) = R37 (R37 (R37 (F37 s))) := by
  unfold F37 R37
  rw [Finset.image_image, Finset.image_image, Finset.image_image, Finset.image_image]
  congr 1
  funext p
  simp [turn37, reflect37]

theorem Omino.norm_R (s t : Shape37) (h : norm37 s = norm37 t) :
    norm37 (R37 s) = norm37 (R37 t) := by
  obtain ⟨d, rfl⟩ := (Omino.norm_iff s t).mp h
  rw [Omino.R_tr, Omino.norm_tr]

theorem Omino.spins_congr (s t : Shape37) (h : norm37 s = norm37 t) : spins37 s = spins37 t := by
  have h1 := Omino.norm_R s t h
  have h2 := Omino.norm_R _ _ h1
  have h3 := Omino.norm_R _ _ h2
  unfold spins37
  rw [h, h1, h2, h3]

theorem Omino.spins_R (s : Shape37) : spins37 (R37 s) = spins37 s := by
  unfold spins37
  rw [Omino.R_four]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem Omino.rel_iff (s t : Shape37) : oneRelation37 s t ↔ norm37 t ∈ spins37 s := by
  simp only [oneRelation37, spins37, Finset.mem_insert, Finset.mem_singleton, exists_or,
    ← Omino.norm_iff, eq_comm (a := norm37 t)]

theorem Omino.spins_of_mem (s t : Shape37) (h : norm37 t ∈ spins37 s) :
    spins37 s = spins37 t := by
  simp only [spins37, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h
  · exact (Omino.spins_congr _ _ h).symm
  · rw [Omino.spins_congr _ _ h, Omino.spins_R]
  · rw [Omino.spins_congr _ _ h, Omino.spins_R, Omino.spins_R]
  · rw [Omino.spins_congr _ _ h, Omino.spins_R, Omino.spins_R, Omino.spins_R]

theorem Omino.self_mem (t : Shape37) : norm37 t ∈ spins37 t := by simp [spins37]

theorem Omino.spins_iff (s t : Shape37) : spins37 s = spins37 t ↔ oneRelation37 s t := by
  rw [Omino.rel_iff]
  exact ⟨fun h => h ▸ Omino.self_mem t, Omino.spins_of_mem s t⟩

theorem Omino.spins_F (s t : Shape37) (h : spins37 s = spins37 t) :
    spins37 (F37 s) = spins37 (F37 t) := by
  have base : ∀ a b : Shape37, norm37 a = norm37 b → spins37 (F37 a) = spins37 (F37 b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := (Omino.norm_iff a b).mp hab
    rw [Omino.F_tr]
    exact Omino.spins_congr _ _ (Omino.norm_tr _ _).symm
  have turn : ∀ a : Shape37, spins37 (F37 (R37 a)) = spins37 (F37 a) := by
    intro a
    rw [Omino.F_R, Omino.spins_R, Omino.spins_R, Omino.spins_R]
  have hm : norm37 t ∈ spins37 s := h ▸ Omino.self_mem t
  simp only [spins37, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h
  · exact (base _ _ h).symm
  · rw [base _ _ h, turn]
  · rw [base _ _ h, turn, turn]
  · rw [base _ _ h, turn, turn, turn]

theorem Omino.full_F (s : Shape37) : full37 (F37 s) = full37 s := by
  unfold full37
  rw [Omino.F_two, Finset.union_comm]

theorem Omino.full_congr (s t : Shape37) (h : spins37 s = spins37 t) : full37 s = full37 t := by
  unfold full37
  rw [h, Omino.spins_F s t h]

theorem Omino.full_iff (s t : Shape37) :
    full37 s = full37 t ↔ oneRelation37 s t ∨ oneRelation37 (F37 s) t := by
  constructor
  · intro h
    have hm : norm37 t ∈ full37 s := h ▸ Finset.mem_union_left _ (Omino.self_mem t)
    rcases Finset.mem_union.mp hm with h | h
    · exact Or.inl ((Omino.rel_iff _ _).mpr h)
    · exact Or.inr ((Omino.rel_iff _ _).mpr h)
  · rintro (h | h)
    · exact Omino.full_congr _ _ ((Omino.spins_iff _ _).mpr h)
    · rw [← Omino.full_F s]
      exact Omino.full_congr _ _ ((Omino.spins_iff _ _).mpr h)

theorem Omino.codes {A : Type} [DecidableEq A] (k : ℕ) (code : Shape37 → A)
    (h : ∀ s, code (norm37 s) = code s) (c : A) :
    c ∈ (fixed37 k).image code ↔
      ∃ s : Shape37, s.card = k + 1 ∧ (∃ r, linked37 r s) ∧ code s = c := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, e⟩
    obtain ⟨h1, h2, _⟩ := Omino.sound k s hs
    exact ⟨s, h1, h2, e⟩
  · rintro ⟨s, h1, h2, e⟩
    exact ⟨norm37 s, Omino.complete k s h1 h2, by rw [h, e]⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  have hs : ∀ s, spins37 (norm37 s) = spins37 s := fun s =>
    Omino.spins_congr _ _ (Omino.norm_norm s)
  refine ⟨⟨fixed37 k, rfl, ?_, Omino.norm_iff⟩,
    ⟨(fixed37 k).image spins37, rfl, Omino.codes k spins37 hs, Omino.spins_iff⟩,
    ⟨(fixed37 k).image full37, rfl,
      Omino.codes k full37 (fun s => Omino.full_congr _ _ (hs s)), Omino.full_iff⟩⟩
  intro c
  constructor
  · intro hc
    obtain ⟨h1, h2, h3⟩ := Omino.sound k c hc
    exact ⟨c, h1, h2, h3⟩
  · rintro ⟨s, h1, h2, rfl⟩
    exact Omino.complete k s h1 h2
