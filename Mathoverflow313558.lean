module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Minimal number of colours in distinguishing colouring of biconnected graphs

We resolve MathOverflow question 313558 (posted by Lviv Scottish Book on 23 October 2018 and
edited on 28 October 2018, recording the problem posed on 7 April 2018 by Wilfried Imrich, Rafal
Kalinowski, and Monika Pilsniak on page 21 of Volume 1 of the Lviv Scottish Book) in the
affirmative: every finite biconnected simple graph `G` with minimum degree `delta` and maximum
degree `Delta` admits a distinguishing (not necessarily proper) edge-colouring with
`1 + ceil(Delta^(1/delta))` colours.

More generally, dropping biconnectivity altogether, we prove the finite case of the conjecture
formulated by Monika Pilsniak and Mariusz Wozniak, independently by Saeid Alikhani and Samaneh
Soltani (2017), and stated as Conjecture 1.6 (first part) by Wilfried Imrich, Rafal Kalinowski,
Monika Pilsniak, and Mariusz Wozniak (2020) and in Section 1 (first part) by Florian Lehner,
Monika Pilsniak, and Marcin Stawiski (2020): every finite connected simple graph `G` with
`2 <= delta` and `Delta <= m ^ delta` (`2 <= m`) admits a distinguishing `(m + 1)`-edge-colouring
whose top colour is supported on an induced tree with nonempty independent complement (the
blue-trunk depth-first search spanning tree construction), and hence every finite connected simple
graph `G` with `2 <= delta` admits a distinguishing `(1 + ceil(Delta^(1/delta)))`-edge-colouring.
(The countably infinite case of Conjecture 1.6 remains open.)

As direct consequences we establish the sharp exponential three-colour bound `D'(G) <= 3` whenever
`2 <= delta` and `Delta <= 2 ^ delta` (strengthening the linear regime `Delta <= 2 * delta` of
Mariusz Grech and Andrzej Kisielewicz, 2022), recover the finite three-colour theorem for
connected regular graphs (Lehner, Pilsniak, and Stawiski, 2020, 2022) and the finite
`1 + ceil(sqrt(Delta))` bound for connected graphs without pendant edges (Imrich, Kalinowski,
Pilsniak, and Wozniak, 2020), and formalize complete-bipartite sharpness across the entire window
`m ^ d - k <= q <= m ^ d` with `m ^ k < d` (covering all `q = m ^ d` and the sub-power examples
noted by Lehner, Pilsniak, and Stawiski, 2020, via Michael J. Fisher and Garth Isaak, 2008, and
Wilfried Imrich, Janja Jerebic, and Sandi Klavzar, 2008).
-/

@[expose] public section

namespace Mathoverflow313558

/-- `G` is biconnected: at least three vertices, connected, and still connected after deleting
any one vertex. -/
def IsBiconnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected

/-- The edge colouring `c` is distinguishing: the only automorphism of `G` preserving the colour
of every edge is the identity. -/
def IsDistinguishing {V : Type} {k : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin k) : Prop :=
  ∀ φ : G ≃g G, (∀ e ∈ G.edgeSet, c (e.map φ) = c e) → φ = 1

/-- The spanning subgraph of `G` formed by all edges assigned colour `a` under `c`. -/
def colorSubgraph {V : Type} {k : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin k)
    (a : Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c s(u, v) = a
  symm := ⟨fun _ _ h => ⟨h.1.symm, (congrArg c Sym2.eq_swap).trans h.2⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- An `(m + 1)`-edge-colouring `c` of `G` has blue trunk `I` if every edge of the top colour
`Fin.last m` has both endpoints in `I`, the top-colour edges on `I` form a tree, and the
complement `I^c` is a nonempty independent set of `G`. -/
def HasBlueTrunk {V : Type} {m : ℕ} (G : SimpleGraph V)
    (c : Sym2 V → Fin (m + 1)) (I : Set V) : Prop :=
  Iᶜ.Nonempty ∧ (∀ ⦃u v : V⦄, u ∉ I → v ∉ I → ¬G.Adj u v) ∧
    ((colorSubgraph G c (Fin.last m)).induce I).IsTree ∧
    ∀ ⦃u v : V⦄, G.Adj u v → c s(u, v) = Fin.last m → u ∈ I ∧ v ∈ I

private theorem exists_not_mem_of_card_lt {α : Type} {B S : Finset α}
    (h : S.card < B.card) : ∃ x ∈ B, x ∉ S := by
  by_contra hno
  have hsub : B ⊆ S := by
    intro x hx
    by_contra hxs
    exact hno ⟨x, hx, hxs⟩
  exact (not_le_of_gt h) (Finset.card_le_card hsub)

private theorem exists_greedy_avoiding {α : Type} {M : ℕ} (hM : 0 < M)
    (B : ℕ → Finset α) (hB : ∀ i, (B i).card = M) (forb : Finset α)
    (n : ℕ) (hn : forb.card + n ≤ M) :
    ∃ f : ℕ → α, (∀ i < n, f i ∈ B i ∧ f i ∉ forb) ∧
      ∀ i < n, ∀ j < n, f i = f j → i = j := by
  let : DecidableEq α := Classical.decEq α
  induction n with
  | zero =>
    obtain ⟨x₀, -⟩ := Finset.card_pos.mp (by rw [hB 0]; exact hM)
    exact ⟨fun _ => x₀,
      fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨f, hf_mem, hf_inj⟩ := ih (by omega)
    let used : Finset α := forb ∪ (Finset.range n).image f
    have hused : used.card < (B n).card := by
      rw [hB n]
      have h1 : used.card ≤ forb.card + ((Finset.range n).image f).card := Finset.card_union_le _ _
      have h2 : ((Finset.range n).image f).card ≤ (Finset.range n).card := Finset.card_image_le
      rw [Finset.card_range] at h2
      omega
    obtain ⟨x, hxB, hxU⟩ := exists_not_mem_of_card_lt hused
    have hx_forb : x ∉ forb := fun h => hxU (Finset.mem_union_left _ h)
    have hx_prev : ∀ i < n, x ≠ f i := fun i hi h =>
      hxU (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, h.symm⟩))
    refine ⟨fun i => if i = n then x else f i, ?_, ?_⟩
    · intro i hi
      by_cases hin : i = n
      · subst hin
        simp only [↓reduceIte]
        exact ⟨hxB, hx_forb⟩
      · simp only [hin, ↓reduceIte]
        exact hf_mem i (by omega)
    · intro i hi j hj hij
      by_cases hin : i = n
      · by_cases hjn : j = n
        · omega
        · simp only [hin, hjn, ↓reduceIte] at hij
          exact absurd hij (hx_prev j (by omega))
      · by_cases hjn : j = n
        · simp only [hin, hjn, ↓reduceIte] at hij
          exact absurd hij.symm (hx_prev i (by omega))
        · simp only [hin, hjn, ↓reduceIte] at hij
          exact hf_inj i (by omega) j (by omega) hij

private theorem exists_transversal_avoiding {α ι : Type} [Fintype ι]
    {M : ℕ} {A : ι → Set α}
    (hA : ∀ i, ∃ B : Finset α, B.card = M ∧ (B : Set α) ⊆ A i)
    (forb : Finset α) (hcard : forb.card + Fintype.card ι ≤ M) :
    ∃ g : ι → α, (∀ i, g i ∈ A i ∧ g i ∉ forb) ∧ Function.Injective g := by
  cases isEmpty_or_nonempty ι with
  | inl hE =>
    exact ⟨isEmptyElim, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | inr hNE =>
    have hM : 0 < M := by
      have := Fintype.card_pos (α := ι)
      omega
    let n := Fintype.card ι
    let e : ι ≃ Fin n := Fintype.equivFin ι
    let i0 : ι := hNE.some
    let B : ℕ → Finset α := fun t =>
      if ht : t < n then Classical.choose (hA (e.symm ⟨t, ht⟩))
      else Classical.choose (hA i0)
    have hB : ∀ t, (B t).card = M := by
      intro t
      by_cases ht : t < n
      · simp only [B, ht, ↓reduceDIte]
        exact (Classical.choose_spec (hA (e.symm ⟨t, ht⟩))).1
      · simp only [B, ht, ↓reduceDIte]
        exact (Classical.choose_spec (hA i0)).1
    obtain ⟨f, hf_mem, hf_inj⟩ := exists_greedy_avoiding hM B hB forb n hcard
    refine ⟨fun i => f (e i).1, ?_, ?_⟩
    · intro i
      have hi : (e i).1 < n := (e i).2
      obtain ⟨hfiB, hfiF⟩ := hf_mem (e i).1 hi
      simp only [B, hi, ↓reduceDIte, e.symm_apply_apply] at hfiB
      exact ⟨(Classical.choose_spec (hA i)).2 hfiB, hfiF⟩
    · intro i j hij
      have hval := hf_inj (e i).1 (e i).2 (e j).1 (e j).2 hij
      exact e.injective (Fin.ext hval)

private theorem exists_many_transversal_finsets {α ι : Type} [DecidableEq α] [Fintype ι]
    {M : ℕ} {A : ι → Set α}
    (hpos : 0 < Fintype.card ι) (hlt : Fintype.card ι < M)
    (hA : ∀ i, ∃ B : Finset α, B.card = M ∧ (B : Set α) ⊆ A i) :
    ∃ g : Fin M → ι → α,
      (∀ t i, g t i ∈ A i) ∧
      (∀ t, Function.Injective (g t)) ∧
      Function.Injective (fun t => Finset.univ.image (g t)) := by
  have hM : 0 < M := by omega
  let k := Fintype.card ι
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  have hk1 : 1 ≤ k := hpos
  let iLast : Fin k := ⟨k - 1, by omega⟩
  let Bfn : Fin k → Finset α := fun i => Classical.choose (hA (e i))
  have hBcard : ∀ i, (Bfn i).card = M := fun i => (Classical.choose_spec (hA (e i))).1
  have hBsub : ∀ i, (Bfn i : Set α) ⊆ A (e i) := fun i => (Classical.choose_spec (hA (e i))).2
  let Bnat : ℕ → Finset α := fun s =>
    if hs : s < k then Bfn ⟨s, hs⟩ else Bfn iLast
  have hBnat : ∀ s, (Bnat s).card = M := by
    intro s
    by_cases hs : s < k
    · simp only [Bnat, hs, ↓reduceDIte, hBcard]
    · simp only [Bnat, hs, ↓reduceDIte, hBcard]
  obtain ⟨x, hx_mem, hx_inj⟩ := exists_greedy_avoiding hM Bnat hBnat ∅ (k - 1) (by
    rw [Finset.card_empty]; omega)
  have hxA : ∀ s (hs : s < k - 1), x s ∈ A (e ⟨s, by omega⟩) := by
    intro s hs
    have h1 := (hx_mem s hs).1
    have hsk : s < k := by omega
    simp only [Bnat, hsk, ↓reduceDIte] at h1
    exact hBsub ⟨s, hsk⟩ h1
  let P : Finset α := (Finset.range (k - 1)).image x
  have hPcard : P.card = k - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact hx_inj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab
  have hrem : M - (k - 1) ≤ (Bfn iLast \ P).card := by
    have h1 := Finset.card_sdiff_add_card_inter (Bfn iLast) P
    have h2 : (Bfn iLast ∩ P).card ≤ P.card := Finset.card_le_card Finset.inter_subset_right
    rw [hBcard iLast] at h1
    rw [hPcard] at h2
    omega
  obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hrem
  let eY : Fin (M - (k - 1)) ≃ Y := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hYcard])).symm
  have htail : ∀ j : Fin (k - 1), ∃ h : Fin k → α,
      (∀ i, h i ∈ A (e i)) ∧ Function.Injective h ∧
      (∀ s < j.1, x s ∈ Finset.univ.image h) ∧ x j.1 ∉ Finset.univ.image h := by
    intro j
    let pre : Finset α := (Finset.range j.1).image x
    have hpre_le : pre.card ≤ j.1 := by
      have := Finset.card_image_le (s := Finset.range j.1) (f := x)
      rw [Finset.card_range] at this
      exact this
    let forb : Finset α := insert (x j.1) pre
    have hforb : forb.card + (k - j.1) ≤ M := by
      have hci : forb.card ≤ pre.card + 1 := Finset.card_insert_le (x j.1) pre
      omega
    let Bsh : ℕ → Finset α := fun s => Bnat (j.1 + s)
    obtain ⟨f, hf_mem, hf_inj⟩ :=
      exists_greedy_avoiding hM Bsh (fun _ => hBnat _) forb (k - j.1) hforb
    let h : Fin k → α := fun i => if i.1 < j.1 then x i.1 else f (i.1 - j.1)
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hij : i.1 < j.1
      · simp only [h, hij, ↓reduceIte]
        exact hxA i.1 (by omega)
      · simp only [h, hij, ↓reduceIte]
        have h1 := (hf_mem (i.1 - j.1) (by omega)).1
        have heq : j.1 + (i.1 - j.1) = i.1 := by omega
        simp only [Bsh, heq, Bnat, i.2, ↓reduceDIte] at h1
        exact hBsub i h1
    · intro i₁ i₂ heq
      by_cases h1 : i₁.1 < j.1
      · by_cases h2 : i₂.1 < j.1
        · simp only [h, h1, h2, ↓reduceIte] at heq
          exact Fin.ext (hx_inj i₁.1 (by omega) i₂.1 (by omega) heq)
        · simp only [h, h1, h2, ↓reduceIte] at heq
          have hnf := (hf_mem (i₂.1 - j.1) (by omega)).2
          have hmem : x i₁.1 ∈ forb :=
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i₁.1, Finset.mem_range.mpr h1, rfl⟩)
          exact absurd (heq ▸ hmem) hnf
      · by_cases h2 : i₂.1 < j.1
        · simp only [h, h1, h2, ↓reduceIte] at heq
          have hnf := (hf_mem (i₁.1 - j.1) (by omega)).2
          have hmem : x i₂.1 ∈ forb :=
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i₂.1, Finset.mem_range.mpr h2, rfl⟩)
          exact absurd (heq.symm ▸ hmem) hnf
        · simp only [h, h1, h2, ↓reduceIte] at heq
          have hd := hf_inj (i₁.1 - j.1) (by omega) (i₂.1 - j.1) (by omega) heq
          exact Fin.ext (by omega)
    · intro s hs
      refine Finset.mem_image.mpr ⟨⟨s, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [h, hs, ↓reduceIte]
    · intro hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
      by_cases hij : i.1 < j.1
      · simp only [h, hij, ↓reduceIte] at hi
        have := hx_inj i.1 (by omega) j.1 j.2 hi
        omega
      · simp only [h, hij, ↓reduceIte] at hi
        exact (hf_mem (i.1 - j.1) (by omega)).2 (hi ▸ Finset.mem_insert_self _ _)
  let gFin : Fin M → Fin k → α := fun t =>
    if ht : t.1 < M - (k - 1) then
      fun i => if i.1 < k - 1 then x i.1 else (eY ⟨t.1, ht⟩).1
    else
      Classical.choose (htail ⟨t.1 - (M - (k - 1)), by omega⟩)
  have hgFin_A : ∀ t i, gFin t i ∈ A (e i) := by
    intro t i
    by_cases ht : t.1 < M - (k - 1)
    · simp only [gFin, ht, ↓reduceDIte]
      by_cases hi : i.1 < k - 1
      · simp only [hi, ↓reduceIte]
        exact hxA i.1 hi
      · simp only [hi, ↓reduceIte]
        have hiL : i = iLast := Fin.ext (by simp only [iLast]; omega)
        rw [hiL]
        exact hBsub iLast (Finset.mem_sdiff.mp (hYsub (eY ⟨t.1, ht⟩).2)).1
    · simp only [gFin, ht, ↓reduceDIte]
      exact (Classical.choose_spec (htail ⟨t.1 - (M - (k - 1)), by omega⟩)).1 i
  have hgFin_inj : ∀ t, Function.Injective (gFin t) := by
    intro t
    by_cases ht : t.1 < M - (k - 1)
    · intro i₁ i₂ heq
      have hyP : (eY ⟨t.1, ht⟩).1 ∉ P := (Finset.mem_sdiff.mp (hYsub (eY ⟨t.1, ht⟩).2)).2
      simp only [gFin, ht, ↓reduceDIte] at heq
      by_cases h1 : i₁.1 < k - 1
      · by_cases h2 : i₂.1 < k - 1
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Fin.ext (hx_inj i₁.1 h1 i₂.1 h2 heq)
        · simp only [h1, h2, ↓reduceIte] at heq
          exact absurd (heq ▸ Finset.mem_image.mpr ⟨i₁.1, Finset.mem_range.mpr h1, rfl⟩) hyP
      · by_cases h2 : i₂.1 < k - 1
        · simp only [h1, h2, ↓reduceIte] at heq
          exact absurd (heq.symm ▸ Finset.mem_image.mpr ⟨i₂.1, Finset.mem_range.mpr h2, rfl⟩) hyP
        · exact Fin.ext (by omega)
    · simp only [gFin, ht, ↓reduceDIte]
      exact (Classical.choose_spec (htail ⟨t.1 - (M - (k - 1)), by omega⟩)).2.1
  have hhead_im : ∀ (t : Fin M) (ht : t.1 < M - (k - 1)),
      Finset.univ.image (gFin t) = insert (eY ⟨t.1, ht⟩).1 P := by
    intro t ht
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, P,
      Finset.mem_range, gFin, ht, ↓reduceDIte]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 < k - 1
      · simp only [hi, ↓reduceIte]
        exact Or.inr ⟨i.1, hi, rfl⟩
      · simp only [hi, ↓reduceIte]
        exact Or.inl trivial
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · refine ⟨iLast, ?_⟩
        have hn : ¬iLast.1 < k - 1 := by simp only [iLast]; omega
        simp only [hn, ↓reduceIte]
      · refine ⟨⟨s, by omega⟩, ?_⟩
        simp only [hs, ↓reduceIte]
  refine ⟨fun t i => gFin t (e.symm i), ?_, ?_, ?_⟩
  · intro t i
    have := hgFin_A t (e.symm i)
    rw [e.apply_symm_apply] at this
    exact this
  · intro t i₁ i₂ heq
    exact e.symm.injective (hgFin_inj t heq)
  · intro t₁ t₂ heq
    have him : Finset.univ.image (gFin t₁) = Finset.univ.image (gFin t₂) := by
      ext z
      have hz := Finset.ext_iff.mp heq z
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨fun ⟨a, ha⟩ => by obtain ⟨i, hi⟩ := hz.mp ⟨e a, by simpa using ha⟩; exact ⟨_, hi⟩,
        fun ⟨a, ha⟩ => by obtain ⟨i, hi⟩ := hz.mpr ⟨e a, by simpa using ha⟩; exact ⟨_, hi⟩⟩
    by_cases h1 : t₁.1 < M - (k - 1)
    · by_cases h2 : t₂.1 < M - (k - 1)
      · rw [hhead_im t₁ h1, hhead_im t₂ h2] at him
        have hy1P : (eY ⟨t₁.1, h1⟩).1 ∉ P := (Finset.mem_sdiff.mp (hYsub (eY ⟨t₁.1, h1⟩).2)).2
        have hmem : (eY ⟨t₁.1, h1⟩).1 ∈ insert (eY ⟨t₂.1, h2⟩).1 P :=
          him ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with hEq | hInP
        · have hidx := eY.injective (Subtype.ext hEq)
          exact Fin.ext (by simpa using congrArg Fin.val hidx)
        · exact absurd hInP hy1P
      · let j₂ : Fin (k - 1) := ⟨t₂.1 - (M - (k - 1)), by omega⟩
        have hxj_in : x j₂.1 ∈ Finset.univ.image (gFin t₁) := by
          rw [hhead_im t₁ h1]
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j₂.1, Finset.mem_range.mpr j₂.2, rfl⟩)
        have hxj_out : x j₂.1 ∉ Finset.univ.image (gFin t₂) := by
          simp only [gFin, h2, ↓reduceDIte]
          exact (Classical.choose_spec (htail j₂)).2.2.2
        exact absurd (him ▸ hxj_in) hxj_out
    · by_cases h2 : t₂.1 < M - (k - 1)
      · let j₁ : Fin (k - 1) := ⟨t₁.1 - (M - (k - 1)), by omega⟩
        have hxj_in : x j₁.1 ∈ Finset.univ.image (gFin t₂) := by
          rw [hhead_im t₂ h2]
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j₁.1, Finset.mem_range.mpr j₁.2, rfl⟩)
        have hxj_out : x j₁.1 ∉ Finset.univ.image (gFin t₁) := by
          simp only [gFin, h1, ↓reduceDIte]
          exact (Classical.choose_spec (htail j₁)).2.2.2
        exact absurd (him.symm ▸ hxj_in) hxj_out
      · let j₁ : Fin (k - 1) := ⟨t₁.1 - (M - (k - 1)), by omega⟩
        let j₂ : Fin (k - 1) := ⟨t₂.1 - (M - (k - 1)), by omega⟩
        rcases lt_trichotomy j₁.1 j₂.1 with hlt12 | heq12 | hlt21
        · have hout : x j₁.1 ∉ Finset.univ.image (gFin t₁) := by
            simp only [gFin, h1, ↓reduceDIte]
            exact (Classical.choose_spec (htail j₁)).2.2.2
          have hin : x j₁.1 ∈ Finset.univ.image (gFin t₂) := by
            simp only [gFin, h2, ↓reduceDIte]
            exact (Classical.choose_spec (htail j₂)).2.2.1 j₁.1 hlt12
          exact absurd (him.symm ▸ hin) hout
        · simp only [j₁, j₂] at heq12
          exact Fin.ext (by omega)
        · have hout : x j₂.1 ∉ Finset.univ.image (gFin t₂) := by
            simp only [gFin, h2, ↓reduceDIte]
            exact (Classical.choose_spec (htail j₂)).2.2.2
          have hin : x j₂.1 ∈ Finset.univ.image (gFin t₁) := by
            simp only [gFin, h1, ↓reduceDIte]
            exact (Classical.choose_spec (htail j₁)).2.2.1 j₂.1 hlt21
          exact absurd (him ▸ hin) hout

private theorem exists_asymmetric_tuple_finset {U : Type} [Fintype U]
    {m : ℕ} (hm : 2 ≤ m) (a b : U) (hab : a ≠ b) (s : ℕ)
    (hs_pos : 1 ≤ s) (hs_lt : s < m ^ Fintype.card U) :
    ∃ F : Finset (U → Fin m), F.card = s ∧
      (F.filter (fun f => f a = ⟨1, by omega⟩)).card <
        (F.filter (fun f => f b = ⟨1, by omega⟩)).card := by
  let : DecidableEq U := Classical.decEq U
  let one : Fin m := ⟨1, by omega⟩
  let zero : Fin m := ⟨0, by omega⟩
  have h01 : zero ≠ one := fun h => by
    have := congrArg Fin.val h
    simp only [zero, one] at this
    omega
  let neg : Finset (U → Fin m) := Finset.univ.filter (fun f => f a ≠ one ∧ f b = one)
  let pos : Finset (U → Fin m) := Finset.univ.filter (fun f => f a = one ∧ f b ≠ one)
  let zer : Finset (U → Fin m) := Finset.univ.filter (fun f => (f a = one ↔ f b = one))
  have hneg_pos : 0 < neg.card := by
    refine Finset.card_pos.mpr ⟨fun u => if u = b then one else zero, ?_⟩
    simp only [neg, Finset.mem_filter, Finset.mem_univ, true_and, hab, ↓reduceIte]
    exact ⟨h01, trivial⟩
  have hneg_eq_pos : neg.card = pos.card := by
    refine Finset.card_bij (fun f _ u => if u = a then f b else if u = b then f a else f u)
      ?_ ?_ ?_
    · intro f hf
      simp only [neg, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and, hab.symm, ↓reduceIte]
      exact ⟨hf.2, hf.1⟩
    · intro f₁ _ f₂ _ heq
      funext u
      have hu := congrFun heq u
      by_cases hua : u = a
      · subst hua
        have hb := congrFun heq b
        simp only [hab.symm, ↓reduceIte] at hb
        exact hb
      · by_cases hub : u = b
        · subst hub
          have ha := congrFun heq a
          simp only [↓reduceIte] at ha
          exact ha
        · simp only [hua, hub, ↓reduceIte] at hu
          exact hu
    · intro g hg
      simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun u => if u = a then g b else if u = b then g a else g u, ?_, ?_⟩
      · simp only [neg, Finset.mem_filter, Finset.mem_univ, true_and, hab.symm, ↓reduceIte]
        exact ⟨hg.2, hg.1⟩
      · funext u
        by_cases hua : u = a
        · subst hua; simp only [hab.symm, ↓reduceIte]
        · by_cases hub : u = b
          · subst hub; simp only [hab.symm, ↓reduceIte]
          · simp only [hua, hub, ↓reduceIte]
  have hdj_nz : Disjoint neg zer := Finset.disjoint_left.mpr fun f h1 h2 => by
    simp only [neg, zer, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.1 (h2.mpr h1.2)
  have hdj_np : Disjoint neg pos := Finset.disjoint_left.mpr fun f h1 h2 => by
    simp only [neg, pos, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.1 h2.1
  have hdj_zp : Disjoint zer pos := Finset.disjoint_left.mpr fun f h1 h2 => by
    simp only [zer, pos, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.2 (h1.mp h2.1)
  have huniv : neg ∪ zer ∪ pos = Finset.univ := by
    ext f
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, neg, zer, pos, Finset.mem_filter,
      true_and]
    by_cases ha : f a = one <;> by_cases hb : f b = one <;> simp [ha, hb]
  have htot : neg.card + zer.card + pos.card = m ^ Fintype.card U := by
    have h1 : (neg ∪ zer ∪ pos).card = neg.card + zer.card + pos.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_np, hdj_zp⟩),
        Finset.card_union_of_disjoint hdj_nz]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    exact h1.symm
  have hfilt_neg_a : ∀ S : Finset (U → Fin m), S ⊆ neg →
      (S.filter (fun f => f a = one)).card = 0 := fun S hS =>
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hf =>
      (Finset.mem_filter.mp (hS hf)).2.1)
  have hfilt_neg_b : ∀ S : Finset (U → Fin m), S ⊆ neg →
      (S.filter (fun f => f b = one)).card = S.card := fun S hS =>
    congrArg Finset.card (Finset.filter_true_of_mem fun f hf =>
      (Finset.mem_filter.mp (hS hf)).2.2)
  have hfilt_zer : ∀ S : Finset (U → Fin m), S ⊆ zer →
      (S.filter (fun f => f a = one)).card = (S.filter (fun f => f b = one)).card := fun S hS =>
    congrArg Finset.card (Finset.filter_congr fun f hf => (Finset.mem_filter.mp (hS hf)).2)
  have hfilt_pos_a : ∀ S : Finset (U → Fin m), S ⊆ pos →
      (S.filter (fun f => f a = one)).card = S.card := fun S hS =>
    congrArg Finset.card (Finset.filter_true_of_mem fun f hf =>
      (Finset.mem_filter.mp (hS hf)).2.1)
  have hfilt_pos_b : ∀ S : Finset (U → Fin m), S ⊆ pos →
      (S.filter (fun f => f b = one)).card = 0 := fun S hS =>
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hf =>
      (Finset.mem_filter.mp (hS hf)).2.2)
  by_cases h1 : s ≤ neg.card
  · obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq h1
    refine ⟨F, hFcard, ?_⟩
    rw [hfilt_neg_a F hFsub, hfilt_neg_b F hFsub, hFcard]
    omega
  · by_cases h2 : s ≤ neg.card + zer.card
    · obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq (s := zer) (n := s - neg.card)
        (by omega)
      have hdj : Disjoint neg Z := Finset.disjoint_of_subset_right hZsub hdj_nz
      refine ⟨neg ∪ Z, by rw [Finset.card_union_of_disjoint hdj, hZcard]; omega, ?_⟩
      change (Finset.filter (fun f => f a = one) (neg ∪ Z)).card <
        (Finset.filter (fun f => f b = one) (neg ∪ Z)).card
      simp only [Finset.filter_union]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdj),
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdj),
        hfilt_neg_a neg (Finset.Subset.refl _), hfilt_neg_b neg (Finset.Subset.refl _),
        hfilt_zer Z hZsub]
      omega
    · obtain ⟨P, hPsub, hPcard⟩ :=
        Finset.exists_subset_card_eq (s := pos) (n := s - (neg.card + zer.card)) (by omega)
      have hdj : Disjoint (neg ∪ zer) P :=
        Finset.disjoint_of_subset_right hPsub (Finset.disjoint_union_left.mpr ⟨hdj_np, hdj_zp⟩)
      refine ⟨neg ∪ zer ∪ P, by
        rw [Finset.card_union_of_disjoint hdj, Finset.card_union_of_disjoint hdj_nz, hPcard]
        omega, ?_⟩
      change (Finset.filter (fun f => f a = one) (neg ∪ zer ∪ P)).card <
        (Finset.filter (fun f => f b = one) (neg ∪ zer ∪ P)).card
      have hsplit : ∀ p : (U → Fin m) → Prop, [DecidablePred p] →
          ((neg ∪ zer ∪ P).filter p).card =
            (neg.filter p).card + (zer.filter p).card + (P.filter p).card := fun p _ => by
        rw [Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdj),
          Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdj_nz)]
      rw [hsplit (fun f => f a = one), hsplit (fun f => f b = one),
        hfilt_neg_a neg (Finset.Subset.refl _), hfilt_neg_b neg (Finset.Subset.refl _),
        hfilt_zer zer (Finset.Subset.refl _), hfilt_pos_a P hPsub, hfilt_pos_b P hPsub]
      omega

private noncomputable def treeEcc {W : Type} [Fintype W] (H : SimpleGraph W) (u : W) : ℕ :=
  Finset.univ.sup (H.dist u)

private noncomputable def treeCenter {W : Type} [Fintype W] (H : SimpleGraph W) : Set W :=
  {u : W | ∀ v : W, treeEcc H u ≤ treeEcc H v}

private theorem iso_dist_eq {W₁ W₂ : Type} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (ψ : H₁ ≃g H₂) (u v : W₁) : H₂.dist (ψ u) (ψ v) = H₁.dist u v := by
  by_cases hr : H₁.Reachable u v
  · have hr2 : H₂.Reachable (ψ u) (ψ v) := by
      obtain ⟨p⟩ := hr
      exact ⟨p.map ψ.toHom⟩
    apply le_antisymm
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have := H₂.dist_le (p.map ψ.toHom)
      rw [SimpleGraph.Walk.length_map, hp] at this
      exact this
    · obtain ⟨q, hq⟩ := hr2.exists_walk_length_eq_dist
      have hq' := H₁.dist_le ((q.map ψ.symm.toHom).copy (ψ.symm_apply_apply u)
        (ψ.symm_apply_apply v))
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hq] at hq'
      exact hq'
  · have hr2 : ¬H₂.Reachable (ψ u) (ψ v) := by
      intro ⟨q⟩
      exact hr ⟨(q.map ψ.symm.toHom).copy (ψ.symm_apply_apply u) (ψ.symm_apply_apply v)⟩
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr,
      SimpleGraph.dist_eq_zero_of_not_reachable hr2]

private theorem treeCenter_map_mem {W : Type} [Fintype W] {H : SimpleGraph W}
    (ψ : H ≃g H) {u : W} (hu : u ∈ treeCenter H) : ψ u ∈ treeCenter H := by
  have hecc : ∀ x : W, treeEcc H (ψ x) = treeEcc H x := by
    intro x
    apply le_antisymm
    · refine Finset.sup_le fun y _ => ?_
      have hy : y = ψ (ψ.symm y) := (ψ.apply_symm_apply y).symm
      rw [hy, iso_dist_eq]
      exact Finset.le_sup (f := H.dist x) (Finset.mem_univ (ψ.symm y))
    · refine Finset.sup_le fun y _ => ?_
      rw [← iso_dist_eq ψ x y]
      exact Finset.le_sup (f := H.dist (ψ x)) (Finset.mem_univ (ψ y))
  intro v
  have hv : v = ψ (ψ.symm v) := (ψ.apply_symm_apply v).symm
  rw [hecc u, hv, hecc (ψ.symm v)]
  exact hu (ψ.symm v)

private theorem tree_path_length_eq_dist {W : Type} {H : SimpleGraph W} (hH : H.IsTree)
    {u v : W} {p : H.Walk u v} (hp : p.IsPath) : p.length = H.dist u v := by
  let : DecidableEq W := Classical.decEq W
  obtain ⟨q, hq⟩ := hH.connected.exists_walk_length_eq_dist u v
  apply le_antisymm
  · have heq := (hH.existsUnique_path u v).unique hp q.bypass_isPath
    rw [heq, ← hq]
    exact q.length_bypass_le_length
  · exact H.dist_le p

private theorem tree_exists_achieving_ecc {W : Type} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) (u : W) : ∃ v : W, H.dist u v = treeEcc H u := by
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (H.dist u) Finset.univ_nonempty
  refine ⟨v, le_antisymm (Finset.le_sup (f := H.dist u) (Finset.mem_univ v)) ?_⟩
  exact Finset.sup_le fun w _ => hv w (Finset.mem_univ w)

private theorem tree_degree_pos_of_nontrivial {W : Type} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.IsTree) (hcard : 2 ≤ Fintype.card W)
    (u : W) : 1 ≤ H.degree u := by
  obtain ⟨v, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega) u
  obtain ⟨p, -, -⟩ := hH.existsUnique_path u v
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ => exact hadj.degree_pos_left

private theorem tree_end_of_max_dist_degree_one {W : Type} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.IsTree) (hcard : 2 ≤ Fintype.card W)
    (u v : W) (hv : H.dist u v = treeEcc H u) : H.degree v = 1 := by
  have hpos := tree_degree_pos_of_nontrivial hH hcard v
  by_contra hne
  have hgt : 1 < (H.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨p, hp, -⟩ := hH.existsUnique_path u v
  have hplen : p.length = treeEcc H u := (tree_path_length_eq_dist hH hp).trans hv
  obtain ⟨w, hwN, hwne⟩ := Finset.exists_mem_ne hgt p.penultimate
  have hadj : H.Adj v w := (H.mem_neighborFinset v w).mp hwN
  have hwnot : w ∉ p.support := fun hm =>
    hwne (hH.isAcyclic.eq_penultimate_of_adj_end hp hadj hm)
  have hcat : (p.concat hadj).IsPath := hp.concat hwnot hadj
  have hd : H.dist u w = p.length + 1 := by
    rw [← tree_path_length_eq_dist hH hcat, SimpleGraph.Walk.length_concat]
  have hle : H.dist u w ≤ treeEcc H u := Finset.le_sup (f := H.dist u) (Finset.mem_univ w)
  omega

private theorem tree_exists_leaf {W : Type} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.IsTree) (hcard : 2 ≤ Fintype.card W) :
    ∃ v : W, H.degree v = 1 := by
  have : Nonempty W := hH.connected.nonempty
  obtain ⟨v, hv⟩ := tree_exists_achieving_ecc H (Classical.arbitrary W)
  exact ⟨v, tree_end_of_max_dist_degree_one hH hcard _ v hv⟩

private theorem tree_leaf_neighbor_degree_gt_one {W : Type} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.IsTree) (hcard : 3 ≤ Fintype.card W)
    {v w : W} (hv : H.degree v = 1) (hadj : H.Adj v w) : 1 < H.degree w := by
  let : DecidableEq W := Classical.decEq W
  have huniq : ∀ x : W, H.Adj v x → x = w := by
    obtain ⟨z, hz, hzu⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv)
    have hzw : w = z := hzu w hadj
    exact fun x hx => (hzu x hx).trans hzw.symm
  have hpos : 1 ≤ H.degree w := hadj.symm.degree_pos_left
  by_contra hle
  have hw1 : H.degree w = 1 := by omega
  have hwuniq : ∀ x : W, H.Adj w x → x = v := by
    obtain ⟨z, -, hzu⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hw1)
    exact fun x hx => (hzu x hx).trans (hzu v hadj.symm).symm
  have hsub : (Finset.univ : Finset W) ⊆ ({v, w} : Finset W) := by
    intro x _
    obtain ⟨p⟩ := hH.connected v x
    have hwalk : ∀ {a b : W} (q : H.Walk a b), a = v ∨ a = w → b = v ∨ b = w := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | cons hstep _ ih =>
        rcases ha with rfl | rfl
        · exact ih (Or.inr (huniq _ hstep))
        · exact ih (Or.inl (hwuniq _ hstep))
    rcases hwalk p (Or.inl rfl) with rfl | rfl <;> simp
  have hle2 : Fintype.card W ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  omega

private theorem tree_center_structure :
    ∀ (n : ℕ) {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.IsTree →
      ((∃ z : W, treeCenter H = {z}) ∨
        (∃ z₁ z₂ : W, H.Adj z₁ z₂ ∧ treeCenter H = {z₁, z₂})) ∧
      (3 ≤ n → ∀ u ∈ treeCenter H, 1 < H.degree u) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H _ hcard hH
    classical
    have : Nonempty W := hH.connected.nonempty
    by_cases hn2 : n ≤ 2
    · refine ⟨?_, fun h3 => absurd h3 (by omega)⟩
      by_cases hn1 : n ≤ 1
      · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        let z : W := Classical.arbitrary W
        refine Or.inl ⟨z, Set.ext fun u => ?_⟩
        change (∀ v : W, treeEcc H u ≤ treeEcc H v) ↔ u = z
        exact ⟨fun _ => hsub.elim u z, fun _ v => by rw [hsub.elim u v]⟩
      · have hc2 : Fintype.card W = 2 := by omega
        let z₁ : W := Classical.arbitrary W
        obtain ⟨z₂, h12⟩ := Fintype.exists_ne_of_one_lt_card (by omega) z₁
        have huniv : ∀ u : W, u = z₁ ∨ u = z₂ := by
          intro u
          by_contra hno
          have h3 : ({z₁, z₂, u} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton]
              exact fun h => hno (Or.inr h.symm)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨h12.symm, fun h => hno (Or.inl h.symm)⟩
          have hle : ({z₁, z₂, u} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
          omega
        have hadj : H.Adj z₁ z₂ := by
          obtain ⟨p, hp, -⟩ := hH.existsUnique_path z₁ z₂
          cases p with
          | nil => exact absurd rfl h12
          | @cons _ mid _ hstep rest =>
            rcases huniv mid with rfl | rfl
            · exact absurd hstep (H.loopless.irrefl _)
            · exact hstep
        have hecc1 : ∀ u : W, treeEcc H u = 1 := by
          intro u
          rcases huniv u with rfl | rfl
          · apply le_antisymm
            · refine Finset.sup_le fun v _ => ?_
              rcases huniv v with rfl | rfl
              · simp
              · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
            · have := Finset.le_sup (f := H.dist z₁) (Finset.mem_univ z₂)
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at this
              exact this
          · apply le_antisymm
            · refine Finset.sup_le fun v _ => ?_
              rcases huniv v with rfl | rfl
              · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm]
              · simp
            · have := Finset.le_sup (f := H.dist u) (Finset.mem_univ z₁)
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at this
              exact this
        refine Or.inr ⟨z₁, z₂, hadj, Set.ext fun u => ?_⟩
        change (∀ v : W, treeEcc H u ≤ treeEcc H v) ↔ u ∈ ({z₁, z₂} : Set W)
        simp only [hecc1, le_refl, implies_true, true_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact huniv u
    · have hn3 : 3 ≤ Fintype.card W := by omega
      let S : Set W := {u : W | 1 < H.degree u}
      let : DecidablePred (· ∈ S) := fun u => Nat.decLt 1 (H.degree u)
      let H' : SimpleGraph S := H.induce S
      let : DecidableRel H'.Adj := fun a b => ‹DecidableRel H.Adj› a.1 b.1
      obtain ⟨v₀, hv₀⟩ := tree_exists_leaf hH (by omega)
      obtain ⟨w₀, hw₀, -⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv₀
      have hw₀S : w₀ ∈ S := tree_leaf_neighbor_degree_gt_one hH hn3 hv₀ hw₀
      have : Nonempty S := ⟨⟨w₀, hw₀S⟩⟩
      have hcard_lt : Fintype.card S < n := by
        rw [← hcard, Fintype.card_subtype]
        refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub => ?_⟩
        have hvS : 1 < H.degree v₀ := (Finset.mem_filter.mp (hsub (Finset.mem_univ v₀))).2
        omega
      have hpath_in_S : ∀ {a b : W} (ha : a ∈ S) (hb : b ∈ S) {p : H.Walk a b},
          p.IsPath → ∀ x ∈ p.support, x ∈ S := by
        intro a b ha hb p hp x hx
        by_cases hxa : x = a
        · exact hxa ▸ ha
        · by_cases hxb : x = b
          · exact hxb ▸ hb
          · have hpos := tree_degree_pos_of_nontrivial hH (by omega) x
            have hwalk : ∀ {s t : W} (q : H.Walk s t), q.support.Nodup →
                x ∈ q.support → x ≠ s → x ≠ t → 1 < H.degree x := by
              intro s t q
              induction q with
              | nil =>
                intro _ hmem hns _
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
                exact absurd hmem hns
              | @cons s mid t h1 rest ihq =>
                intro hnd hmem hns hnt
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                by_cases hxm : x = mid
                · subst hxm
                  cases rest with
                  | nil => exact absurd rfl hnt
                  | @cons _ nxt _ h2 tail =>
                    have hsn : s ≠ nxt := fun h => by
                      apply hnd.1
                      rw [h, SimpleGraph.Walk.support_cons]
                      exact List.mem_cons_of_mem _ tail.start_mem_support
                    have hc2 : ({s, nxt} : Finset W).card = 2 := Finset.card_pair hsn
                    have hsub : ({s, nxt} : Finset W) ⊆ H.neighborFinset x := by
                      intro y hy
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                      rw [H.mem_neighborFinset]
                      rcases hy with rfl | rfl
                      · exact h1.symm
                      · exact h2
                    have hle := Finset.card_le_card hsub
                    rw [hc2, SimpleGraph.card_neighborFinset_eq_degree] at hle
                    omega
                · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
                  rcases hmem with rfl | hrest
                  · exact absurd rfl hns
                  · exact ihq hnd.2 hrest hxm hnt
            exact hwalk p hp.support_nodup hx hxa hxb
      have hlift : ∀ {a b : W} (p : H.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
          (∀ x ∈ p.support, x ∈ S) → ∃ q : H'.Walk ⟨a, ha⟩ ⟨b, hb⟩, q.length = p.length := by
        intro a b p ha hb hall
        induction p with
        | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
        | @cons a mid b hstep rest ihp =>
          have hm : mid ∈ S := hall mid (by simp [SimpleGraph.Walk.support_cons])
          obtain ⟨q, hq⟩ := ihp hm hb (fun x hx => hall x (by simp [hx]))
          have hstep' : H'.Adj ⟨a, ha⟩ ⟨mid, hm⟩ := hstep
          exact ⟨SimpleGraph.Walk.cons hstep' q, by simp [hq]⟩
      have hH'tree : H'.IsTree := by
        refine ⟨SimpleGraph.Connected.mk fun a b => ?_, hH.isAcyclic.induce S⟩
        obtain ⟨p, hp, -⟩ := hH.existsUnique_path a.1 b.1
        obtain ⟨q, -⟩ := hlift p a.2 b.2 (hpath_in_S a.2 b.2 hp)
        exact ⟨q⟩
      have hdist_eq : ∀ a b : S, H'.dist a b = H.dist a.1 b.1 := by
        intro a b
        apply le_antisymm
        · obtain ⟨p, hp, -⟩ := hH.existsUnique_path a.1 b.1
          obtain ⟨q, hq⟩ := hlift p a.2 b.2 (hpath_in_S a.2 b.2 hp)
          exact (H'.dist_le q).trans (le_of_eq (hq.trans (tree_path_length_eq_dist hH hp)))
        · obtain ⟨q, hq⟩ := hH'tree.connected.exists_walk_length_eq_dist a b
          have hp := H.dist_le (q.map (SimpleGraph.Embedding.induce S).toHom)
          rw [SimpleGraph.Walk.length_map, hq] at hp
          exact hp
      have hecc_S : ∀ a : S, treeEcc H a.1 = treeEcc H' a + 1 := by
        intro a
        apply le_antisymm
        · obtain ⟨v, hv⟩ := tree_exists_achieving_ecc H a.1
          have hv1 : H.degree v = 1 := tree_end_of_max_dist_degree_one hH (by omega) a.1 v hv
          have hav : a.1 ≠ v := fun h => by
            have ha2 : 1 < H.degree a.1 := a.2
            rw [h] at ha2
            omega
          obtain ⟨p, hp, -⟩ := hH.existsUnique_path a.1 v
          have hprev : p.reverse.IsPath := hp.reverse
          cases hr : p.reverse with
          | nil => exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero (by
              rw [← SimpleGraph.Walk.length_reverse, hr]; rfl)) hav
          | @cons _ w _ hvw rest =>
            have hwS : w ∈ S := tree_leaf_neighbor_degree_gt_one hH hn3 hv1 hvw
            have hrest_path : rest.reverse.IsPath := by
              rw [hr] at hprev
              exact hprev.of_cons.reverse
            have hlen : p.length = rest.reverse.length + 1 := by
              have h1 := congrArg SimpleGraph.Walk.length hr
              simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h1
              rw [SimpleGraph.Walk.length_reverse]
              exact h1
            have hdw : H.dist a.1 w = rest.reverse.length :=
              (tree_path_length_eq_dist hH hrest_path).symm
            have hpl : p.length = treeEcc H a.1 := (tree_path_length_eq_dist hH hp).trans hv
            let wS : S := ⟨w, hwS⟩
            have hle : H'.dist a wS ≤ treeEcc H' a :=
              Finset.le_sup (f := H'.dist a) (Finset.mem_univ wS)
            rw [hdist_eq] at hle
            change H.dist a.1 w ≤ treeEcc H' a at hle
            omega
        · obtain ⟨b, hb⟩ := tree_exists_achieving_ecc H' a
          obtain ⟨p, hp, -⟩ := hH.existsUnique_path a.1 b.1
          have hb2 : 1 < (H.neighborFinset b.1).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact b.2
          obtain ⟨y, hyN, hyne⟩ := Finset.exists_mem_ne hb2 p.penultimate
          have hby : H.Adj b.1 y := (SimpleGraph.mem_neighborFinset _ _ _).mp hyN
          have hynot : y ∉ p.support := fun hm =>
            hyne (hH.isAcyclic.eq_penultimate_of_adj_end hp hby hm)
          have hcat : (p.concat hby).IsPath := hp.concat hynot hby
          have hdy : H.dist a.1 y = H.dist a.1 b.1 + 1 := by
            rw [← tree_path_length_eq_dist hH hcat, SimpleGraph.Walk.length_concat,
              tree_path_length_eq_dist hH hp]
          have hle : H.dist a.1 y ≤ treeEcc H a.1 :=
            Finset.le_sup (f := H.dist a.1) (Finset.mem_univ y)
          rw [← hb, hdist_eq]
          omega
      have hecc_notS : ∀ v : W, v ∉ S → ∃ a : S, treeEcc H a.1 < treeEcc H v := by
        intro v hvS
        have hvpos := tree_degree_pos_of_nontrivial hH (by omega) v
        have hv1 : H.degree v = 1 := by
          change ¬1 < H.degree v at hvS
          omega
        obtain ⟨w, hvw, hwuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv1
        have hwS : w ∈ S := tree_leaf_neighbor_degree_gt_one hH hn3 hv1 hvw
        refine ⟨⟨w, hwS⟩, ?_⟩
        obtain ⟨x, hx⟩ := tree_exists_achieving_ecc H w
        by_cases hxv : x = v
        · have hew1 : treeEcc H w = 1 := by
            rw [← hx, hxv, SimpleGraph.dist_eq_one_iff_adj.mpr hvw.symm]
          have hw2 : 1 < (H.neighborFinset w).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact hwS
          obtain ⟨y, hyN, hyv⟩ := Finset.exists_mem_ne hw2 v
          have hwy : H.Adj w y := (H.mem_neighborFinset w y).mp hyN
          have hvy : v ≠ y := hyv.symm
          have hwalk2 : (SimpleGraph.Walk.cons hvw (SimpleGraph.Walk.cons hwy
              SimpleGraph.Walk.nil)).IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
              List.nodup_nil, and_true]
            exact ⟨⟨hvw.ne, hvy⟩, hwy.ne, not_false⟩
          have hd2 : H.dist v y = 2 := by
            rw [← tree_path_length_eq_dist hH hwalk2]
            rfl
          have hle : H.dist v y ≤ treeEcc H v :=
            Finset.le_sup (f := H.dist v) (Finset.mem_univ y)
          change treeEcc H w < treeEcc H v
          omega
        · obtain ⟨p, hp, -⟩ := hH.existsUnique_path w x
          have hvnot : v ∉ p.support := by
            intro hmem
            cases p with
            | nil =>
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
              exact hvw.ne hmem
            | @cons _ mid _ hwm rest =>
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
              rcases hmem with hEq | htail
              · exact hvw.ne hEq
              · have hvp : (SimpleGraph.Walk.cons hvw.symm SimpleGraph.Walk.nil).IsPath :=
                  SimpleGraph.Walk.IsPath.of_adj hvw.symm
                have hmv : v ∈ (SimpleGraph.Walk.cons hwm rest).support :=
                  List.mem_cons_of_mem w htail
                have htp : ((SimpleGraph.Walk.cons hwm rest).takeUntil v hmv).IsPath :=
                  hp.takeUntil hmv
                have heq := (hH.existsUnique_path w v).unique htp hvp
                have hmid : mid = v := by
                  rw [SimpleGraph.Walk.takeUntil_cons htail hvw.ne.symm] at heq
                  have hs := congrArg SimpleGraph.Walk.snd heq
                  simpa [SimpleGraph.Walk.snd] using hs
                cases hmid
                cases rest with
                | nil => exact hxv rfl
                | @cons _ nxt _ hvn tail' =>
                  have hnw : nxt = w := hwuniq nxt hvn
                  cases hnw
                  have hnd := hp.support_nodup
                  rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
                    List.nodup_cons] at hnd
                  exact hnd.1 (List.mem_cons_of_mem _ tail'.start_mem_support)
          have hcat : (SimpleGraph.Walk.cons hvw p).IsPath :=
            (SimpleGraph.Walk.cons_isPath_iff hvw p).mpr ⟨hp, hvnot⟩
          have hdv : H.dist v x = treeEcc H w + 1 := by
            rw [← tree_path_length_eq_dist hH hcat, SimpleGraph.Walk.length_cons,
              tree_path_length_eq_dist hH hp, hx]
          have hle : H.dist v x ≤ treeEcc H v :=
            Finset.le_sup (f := H.dist v) (Finset.mem_univ x)
          change treeEcc H w < treeEcc H v
          omega
      have hcenter_eq : treeCenter H = Subtype.val '' treeCenter H' := by
        ext u
        simp only [Set.mem_image]
        constructor
        · intro hu
          have huS : u ∈ S := by
            by_contra hnot
            obtain ⟨a, ha⟩ := hecc_notS u hnot
            exact (not_le_of_gt ha) (hu a.1)
          refine ⟨⟨u, huS⟩, fun b => ?_, rfl⟩
          have hle := hu b.1
          rw [hecc_S ⟨u, huS⟩, hecc_S b] at hle
          omega
        · rintro ⟨a, ha, rfl⟩ v
          by_cases hvS : v ∈ S
          · rw [hecc_S a, hecc_S ⟨v, hvS⟩]
            exact Nat.add_le_add_right (ha ⟨v, hvS⟩) 1
          · obtain ⟨b, hb⟩ := hecc_notS v hvS
            have hle : treeEcc H a.1 ≤ treeEcc H b.1 := by
              rw [hecc_S a, hecc_S b]
              exact Nat.add_le_add_right (ha b) 1
            omega
      obtain ⟨hstr, -⟩ := ih (Fintype.card S) hcard_lt H' rfl hH'tree
      refine ⟨?_, fun _ u hu => by
        rw [hcenter_eq] at hu
        obtain ⟨a, -, rfl⟩ := hu
        exact a.2⟩
      rcases hstr with ⟨z, hz⟩ | ⟨z₁, z₂, hadj, hz⟩
      · refine Or.inl ⟨z.1, ?_⟩
        rw [hcenter_eq, hz, Set.image_singleton]
      · refine Or.inr ⟨z₁.1, z₂.1, hadj, ?_⟩
        rw [hcenter_eq, hz, Set.image_pair]

private theorem exists_noncut_root {V : Type} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ r : V, (G.induce ({r}ᶜ : Set V)).Connected := by
  classical
  have : Nonempty V := hconn.nonempty
  let v₀ : V := Classical.arbitrary V
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image Finset.univ (G.dist v₀) Finset.univ_nonempty
  refine ⟨r, ?_⟩
  have hvr : v₀ ≠ r := by
    intro heq
    subst heq
    obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v₀
    have hpos := hconn.pos_dist_of_ne hx.symm
    have hle := hr x (Finset.mem_univ x)
    rw [SimpleGraph.dist_self] at hle
    omega
  have : Nonempty ({r}ᶜ : Set V) := ⟨⟨v₀, hvr⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  have hreach : ∀ x : ({r}ᶜ : Set V),
      (G.induce ({r}ᶜ : Set V)).Reachable ⟨v₀, hvr⟩ x := by
    intro x
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ x.1
    have hnot : r ∉ p.support := by
      intro hmem
      have hrx : r ≠ x.1 := fun h => x.2 h.symm
      let p₁ := p.takeUntil r hmem
      let p₂ := p.dropUntil r hmem
      have hlen : p₁.length + p₂.length = p.length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
      have hp₂pos : 0 < p₂.length := by
        by_contra h0
        exact hrx (p₂.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h0))
      have hd1 : G.dist v₀ r ≤ p₁.length := G.dist_le p₁
      have hle : G.dist v₀ x.1 ≤ G.dist v₀ r := hr x.1 (Finset.mem_univ x.1)
      omega
    have hind : ∀ {s t : V} (q : G.Walk s t) (hs : s ≠ r) (ht : t ≠ r),
        r ∉ q.support → (G.induce ({r}ᶜ : Set V)).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
      intro s t q hs ht hnr
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons s mid t hstep rest ihq =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnr
        have hm : mid ≠ r := fun h => hnr.2 (h ▸ rest.start_mem_support)
        have hstep' : (G.induce ({r}ᶜ : Set V)).Adj ⟨s, hs⟩ ⟨mid, hm⟩ := hstep
        exact hstep'.reachable.trans (ihq hm ht hnr.2)
    exact hind p hvr x.2 hnot
  exact (hreach a).symm.trans (hreach b)

private def isAncFn {V : Type} (par : V → V) (dep : V → ℕ) (u v : V) : Prop :=
  dep u ≤ dep v ∧ par^[dep v - dep u] v = u

private theorem isAncFn_refl {V : Type} (par : V → V) (dep : V → ℕ) (u : V) :
    isAncFn par dep u u :=
  ⟨le_refl _, by simp⟩

private theorem isAncFn_trans {V : Type} {par : V → V} {dep : V → ℕ} {a b c : V}
    (h1 : isAncFn par dep a b) (h2 : isAncFn par dep b c) : isAncFn par dep a c := by
  refine ⟨le_trans h1.1 h2.1, ?_⟩
  have h1le := h1.1
  have h2le := h2.1
  have hsub : dep c - dep a = (dep b - dep a) + (dep c - dep b) := by omega
  rw [hsub, Function.iterate_add_apply, h2.2, h1.2]

private theorem isAncFn_antisymm {V : Type} {par : V → V} {dep : V → ℕ} {a b : V}
    (h1 : isAncFn par dep a b) (h2 : isAncFn par dep b a) : a = b := by
  have h1le := h1.1
  have h2le := h2.1
  have heq : dep b - dep a = 0 := by omega
  have h := h1.2
  rw [heq, Function.iterate_zero_apply] at h
  exact h.symm

private theorem isAncFn_of_eq_dep {V : Type} {par : V → V} {dep : V → ℕ} {a b w : V}
    (ha : isAncFn par dep a w) (hb : isAncFn par dep b w) (hd : dep a = dep b) : a = b := by
  rw [← ha.2, ← hb.2, hd]

private theorem isAncFn_comparable {V : Type} {par : V → V} {dep : V → ℕ} {a b w : V}
    (ha : isAncFn par dep a w) (hb : isAncFn par dep b w) :
    isAncFn par dep a b ∨ isAncFn par dep b a := by
  rcases le_total (dep a) (dep b) with hle | hle
  · refine Or.inl ⟨hle, ?_⟩
    have hsub : dep w - dep a = (dep b - dep a) + (dep w - dep b) := by
      have := ha.1; have := hb.1; omega
    have h := ha.2
    rw [hsub, Function.iterate_add_apply, hb.2] at h
    exact h
  · refine Or.inr ⟨hle, ?_⟩
    have hsub : dep w - dep b = (dep a - dep b) + (dep w - dep a) := by
      have := ha.1; have := hb.1; omega
    have h := hb.2
    rw [hsub, Function.iterate_add_apply, ha.2] at h
    exact h

private theorem isAncFn_par {V : Type} {par : V → V} {dep : V → ℕ} {u : V}
    (hd : dep (par u) + 1 = dep u) : isAncFn par dep (par u) u :=
  ⟨by omega, by
    have hsub : dep u - dep (par u) = 1 := by omega
    rw [hsub, Function.iterate_one]⟩

private theorem isAncFn_strict_to_par {V : Type} {par : V → V} {dep : V → ℕ} {a u : V}
    (hd : dep (par u) + 1 = dep u) (ha : isAncFn par dep a u) (hne : a ≠ u) :
    isAncFn par dep a (par u) := by
  have hlt : dep a < dep u := by
    rcases eq_or_lt_of_le ha.1 with heq | hlt
    · have h0 : dep u - dep a = 0 := by omega
      have h := ha.2
      rw [h0, Function.iterate_zero_apply] at h
      exact absurd h.symm hne
    · exact hlt
  refine ⟨by omega, ?_⟩
  have hsub : dep u - dep a = (dep (par u) - dep a) + 1 := by omega
  have h := ha.2
  rw [hsub, Function.iterate_succ_apply] at h
  exact h

private structure PartialDFS {V : Type} [DecidableEq V] (G : SimpleGraph V) (r : V) where
  S : Finset V
  par : V → V
  dep : V → ℕ
  cur : V
  r_mem : r ∈ S
  cur_mem : cur ∈ S
  par_r : par r = r
  dep_r : dep r = 0
  step : ∀ u ∈ S, u ≠ r → par u ∈ S ∧ G.Adj (par u) u ∧ dep (par u) + 1 = dep u
  closed : ∀ u ∈ S, ¬isAncFn par dep u cur → ∀ w, G.Adj u w → w ∈ S
  no_cross : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → isAncFn par dep u v ∨ isAncFn par dep v u

private theorem partialDFS_dep_pos {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : V}
    (st : PartialDFS G r) {u : V} (hu : u ∈ st.S) (hne : u ≠ r) : 0 < st.dep u := by
  have := (st.step u hu hne).2.2
  omega

private theorem partialDFS_iter_mem {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : V}
    (st : PartialDFS G r) : ∀ (k : ℕ) {u : V}, u ∈ st.S → k ≤ st.dep u →
      st.par^[k] u ∈ st.S ∧ st.dep (st.par^[k] u) = st.dep u - k := by
  intro k
  induction k with
  | zero => intro u hu _; exact ⟨hu, by simp⟩
  | succ k ih =>
    intro u hu hk
    have hne : u ≠ r := fun h => by
      have := st.dep_r
      subst h; omega
    obtain ⟨hpS, -, hpd⟩ := st.step u hu hne
    rw [Function.iterate_succ_apply]
    obtain ⟨hmem, hd⟩ := ih hpS (by omega)
    exact ⟨hmem, by omega⟩

private theorem partialDFS_root_anc {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : V}
    (st : PartialDFS G r) {u : V} (hu : u ∈ st.S) : isAncFn st.par st.dep r u := by
  refine ⟨by rw [st.dep_r]; exact Nat.zero_le _, ?_⟩
  rw [st.dep_r, Nat.sub_zero]
  obtain ⟨hmem, hd⟩ := partialDFS_iter_mem st (st.dep u) hu (le_refl _)
  rw [Nat.sub_self] at hd
  by_contra hne
  have hpos := partialDFS_dep_pos st hmem hne
  omega

private theorem partialDFS_extend {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (r : V) :
    ∀ (fuel : ℕ) (st : PartialDFS G r),
      2 * (Fintype.card V - st.S.card) + st.dep st.cur ≤ fuel →
      ∃ fin : PartialDFS G r, fin.S = Finset.univ := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hfuel
    have hcard : st.S.card = Fintype.card V := by
      have := Finset.card_le_univ st.S
      omega
    exact ⟨st, Finset.eq_univ_of_card st.S hcard⟩
  | succ fuel ih =>
    intro st hfuel
    by_cases hex : ∃ w : V, w ∉ st.S ∧ G.Adj st.cur w
    · obtain ⟨w, hwS, hadj⟩ := hex
      have hwr : w ≠ r := fun h => hwS (h ▸ st.r_mem)
      have hwcur : w ≠ st.cur := fun h => hwS (h ▸ st.cur_mem)
      let par' : V → V := Function.update st.par w st.cur
      let dep' : V → ℕ := Function.update st.dep w (st.dep st.cur + 1)
      have hiter_eq : ∀ (k : ℕ) {u : V}, u ∈ st.S → par'^[k] u = st.par^[k] u := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ihk =>
          intro u hu
          have huw : u ≠ w := fun h => hwS (h ▸ hu)
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          simp only [par', Function.update_of_ne huw]
          have hpS : st.par u ∈ st.S := by
            by_cases hur : u = r
            · rw [hur, st.par_r]; exact st.r_mem
            · exact (st.step u hu hur).1
          exact ihk hpS
      have hanc_eq : ∀ {u v : V}, u ∈ st.S → v ∈ st.S →
          (isAncFn par' dep' u v ↔ isAncFn st.par st.dep u v) := by
        intro u v hu hv
        have huw : u ≠ w := fun h => hwS (h ▸ hu)
        have hvw : v ≠ w := fun h => hwS (h ▸ hv)
        simp only [isAncFn, dep', Function.update_of_ne huw, Function.update_of_ne hvw,
          hiter_eq _ hv]
      have hanc_w : ∀ {u : V}, u ∈ st.S →
          (isAncFn par' dep' u w ↔ isAncFn st.par st.dep u st.cur) := by
        intro u hu
        have huw : u ≠ w := fun h => hwS (h ▸ hu)
        simp only [isAncFn, dep', Function.update_of_ne huw, Function.update_self]
        constructor
        · rintro ⟨hle, hit⟩
          have hpos : 0 < st.dep st.cur + 1 - st.dep u := by
            rcases eq_or_lt_of_le hle with heq | hlt
            · have h0 : st.dep st.cur + 1 - st.dep u = 0 := by omega
              rw [h0, Function.iterate_zero_apply] at hit
              exact absurd hit.symm huw
            · omega
          have hsub : st.dep st.cur + 1 - st.dep u = (st.dep st.cur - st.dep u) + 1 := by omega
          rw [hsub, Function.iterate_succ_apply] at hit
          simp only [par', Function.update_self, hiter_eq _ st.cur_mem] at hit
          exact ⟨by omega, hit⟩
        · rintro ⟨hle, hit⟩
          refine ⟨by omega, ?_⟩
          have hsub : st.dep st.cur + 1 - st.dep u = (st.dep st.cur - st.dep u) + 1 := by omega
          rw [hsub, Function.iterate_succ_apply]
          simp only [par', Function.update_self, hiter_eq _ st.cur_mem]
          exact hit
      let st' : PartialDFS G r :=
        { S := insert w st.S
          par := par'
          dep := dep'
          cur := w
          r_mem := Finset.mem_insert_of_mem st.r_mem
          cur_mem := Finset.mem_insert_self w st.S
          par_r := by simp only [par', Function.update_of_ne hwr.symm, st.par_r]
          dep_r := by simp only [dep', Function.update_of_ne hwr.symm, st.dep_r]
          step := by
            intro u hu hur
            rcases Finset.mem_insert.mp hu with rfl | huS
            · simp only [par', dep', Function.update_self, Function.update_of_ne hwcur.symm]
              exact ⟨Finset.mem_insert_of_mem st.cur_mem, hadj, trivial⟩
            · have huw : u ≠ w := fun h => hwS (h ▸ huS)
              obtain ⟨hpS, hpa, hpd⟩ := st.step u huS hur
              have hpw : st.par u ≠ w := fun h => hwS (h ▸ hpS)
              simp only [par', dep', Function.update_of_ne huw, Function.update_of_ne hpw]
              exact ⟨Finset.mem_insert_of_mem hpS, hpa, hpd⟩
          closed := by
            intro u hu hnanc y huy
            rcases Finset.mem_insert.mp hu with rfl | huS
            · exact absurd (isAncFn_refl par' dep' u) hnanc
            · have hn : ¬isAncFn st.par st.dep u st.cur := fun h => hnanc ((hanc_w huS).mpr h)
              exact Finset.mem_insert_of_mem (st.closed u huS hn y huy)
          no_cross := by
            intro u hu v hv huv
            rcases Finset.mem_insert.mp hu with rfl | huS
            · rcases Finset.mem_insert.mp hv with rfl | hvS
              · exact Or.inl (isAncFn_refl _ _ _)
              · refine Or.inr ((hanc_w hvS).mpr ?_)
                by_contra hn
                exact hwS (st.closed v hvS hn u huv.symm)
            · rcases Finset.mem_insert.mp hv with rfl | hvS
              · refine Or.inl ((hanc_w huS).mpr ?_)
                by_contra hn
                exact hwS (st.closed u huS hn v huv)
              · rcases st.no_cross u huS v hvS huv with h | h
                · exact Or.inl ((hanc_eq huS hvS).mpr h)
                · exact Or.inr ((hanc_eq hvS huS).mpr h) }
      have hltS : st.S.card < Fintype.card V := Finset.card_lt_univ_of_notMem hwS
      have hcard' : st'.S.card = st.S.card + 1 := Finset.card_insert_of_notMem hwS
      have hdep' : st'.dep st'.cur = st.dep st.cur + 1 := Function.update_self w _ st.dep
      exact ih st' (by omega)
    · have hcur_cl : ∀ w : V, G.Adj st.cur w → w ∈ st.S := by
        intro w hadj
        by_contra hwS
        exact hex ⟨w, hwS, hadj⟩
      by_cases hcr : st.cur = r
      · refine ⟨st, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
        obtain ⟨p⟩ := hconn r v
        have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ st.S → b ∈ st.S := by
          intro a b q ha
          induction q with
          | nil => exact ha
          | @cons a mid _ hstep _ ihq =>
            have hm : mid ∈ st.S := by
              by_cases har : a = r
              · rw [← hcr] at har
                exact hcur_cl mid (har ▸ hstep)
              · refine st.closed a ha ?_ mid hstep
                rw [hcr]
                rintro ⟨hle, -⟩
                have hpos := partialDFS_dep_pos st ha har
                rw [st.dep_r] at hle
                omega
            exact ihq hm
        exact hwalk p st.r_mem
      · obtain ⟨hpS, -, hpd⟩ := st.step st.cur st.cur_mem hcr
        let st' : PartialDFS G r :=
          { S := st.S
            par := st.par
            dep := st.dep
            cur := st.par st.cur
            r_mem := st.r_mem
            cur_mem := hpS
            par_r := st.par_r
            dep_r := st.dep_r
            step := st.step
            closed := by
              intro u hu hnanc w huw
              by_cases huc : u = st.cur
              · exact hcur_cl w (huc ▸ huw)
              · refine st.closed u hu (fun h => hnanc ?_) w huw
                exact isAncFn_strict_to_par hpd h huc
            no_cross := st.no_cross }
        exact ih st'
          (by change 2 * (Fintype.card V - st.S.card) + st.dep (st.par st.cur) ≤ fuel; omega)

private theorem exists_dfs_tree {V : Type} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ (r r₁ : V) (par : V → V) (dep : V → ℕ),
      par r = r ∧ dep r = 0 ∧ r₁ ≠ r ∧ par r₁ = r ∧
      (∀ u : V, u ≠ r → G.Adj (par u) u ∧ dep (par u) + 1 = dep u) ∧
      (∀ u : V, isAncFn par dep r u) ∧
      (∀ u v : V, G.Adj u v → isAncFn par dep u v ∨ isAncFn par dep v u) ∧
      (∀ u : V, u ≠ r → par u = r → u = r₁) := by
  classical
  obtain ⟨r, hr_conn⟩ := exists_noncut_root G hconn hcard
  let st₀ : PartialDFS G r :=
    { S := {r}
      par := fun _ => r
      dep := fun _ => 0
      cur := r
      r_mem := Finset.mem_singleton_self r
      cur_mem := Finset.mem_singleton_self r
      par_r := rfl
      dep_r := rfl
      step := fun u hu hur => absurd (Finset.mem_singleton.mp hu) hur
      closed := fun u hu hn => by
        rw [Finset.mem_singleton.mp hu] at hn
        exact absurd (isAncFn_refl _ _ r) hn
      no_cross := fun u hu v hv _ => by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
        exact Or.inl (isAncFn_refl _ _ r) }
  obtain ⟨fin, hfin⟩ := partialDFS_extend G hconn r (2 * Fintype.card V) st₀ (by
    change 2 * (Fintype.card V - ({r} : Finset V).card) + 0 ≤ 2 * Fintype.card V; omega)
  have hmem : ∀ u : V, u ∈ fin.S := fun u => hfin ▸ Finset.mem_univ u
  have hstep : ∀ u : V, u ≠ r → G.Adj (fin.par u) u ∧ fin.dep (fin.par u) + 1 = fin.dep u :=
    fun u hur => ⟨(fin.step u (hmem u) hur).2.1, (fin.step u (hmem u) hur).2.2⟩
  have hroot : ∀ u : V, isAncFn fin.par fin.dep r u := fun u => partialDFS_root_anc fin (hmem u)
  have hnc : ∀ u v : V, G.Adj u v →
      isAncFn fin.par fin.dep u v ∨ isAncFn fin.par fin.dep v u :=
    fun u v huv => fin.no_cross u (hmem u) v (hmem v) huv
  have hdep_pos : ∀ u : V, u ≠ r → 1 ≤ fin.dep u := fun u hur => by
    have := (hstep u hur).2
    omega
  let topChild : V → V := fun u => fin.par^[fin.dep u - 1] u
  have htop_prop : ∀ u : V, u ≠ r →
      topChild u ≠ r ∧ fin.par (topChild u) = r ∧ isAncFn fin.par fin.dep (topChild u) u := by
    intro u hur
    have hdu := hdep_pos u hur
    obtain ⟨-, hdt⟩ := partialDFS_iter_mem fin (fin.dep u - 1) (hmem u) (by omega)
    have hdt1 : fin.dep (topChild u) = 1 := by change fin.dep (fin.par^[fin.dep u - 1] u) = 1; omega
    have htr : topChild u ≠ r := fun h => by rw [h, fin.dep_r] at hdt1; omega
    have hp0 : fin.dep (fin.par (topChild u)) = 0 := by
      have := (hstep (topChild u) htr).2
      omega
    have hpr : fin.par (topChild u) = r := by
      by_contra hne
      have := hdep_pos _ hne
      omega
    exact ⟨htr, hpr, ⟨by omega, by rw [hdt1]⟩⟩
  have htop_self : ∀ c : V, c ≠ r → fin.par c = r → topChild c = c := by
    intro c hcr hpc
    have hdc : fin.dep c = 1 := by
      have := (hstep c hcr).2
      rw [hpc, fin.dep_r] at this
      omega
    simp only [topChild, hdc, Nat.sub_self, Function.iterate_zero_apply]
  obtain ⟨u₀, hu₀⟩ := Fintype.exists_ne_of_one_lt_card (by omega) r
  let r₁ : V := topChild u₀
  obtain ⟨hr₁_ne, hr₁_par, -⟩ := htop_prop u₀ hu₀
  refine ⟨r, r₁, fin.par, fin.dep, fin.par_r, fin.dep_r, hr₁_ne, hr₁_par,
    hstep, hroot, hnc, ?_⟩
  intro c hcr hpc
  obtain ⟨p⟩ := hr_conn ⟨c, hcr⟩ ⟨r₁, hr₁_ne⟩
  have hconst : ∀ {a b : ({r}ᶜ : Set V)} (q : (G.induce ({r}ᶜ : Set V)).Walk a b),
      topChild a.1 = topChild b.1 := by
    intro a b q
    induction q with
    | nil => rfl
    | @cons a mid _ hadj _ ihq =>
      have heq : topChild a.1 = topChild mid.1 := by
        obtain ⟨hta, hpa, haa⟩ := htop_prop a.1 a.2
        obtain ⟨htm, hpm, ham⟩ := htop_prop mid.1 mid.2
        have hda : fin.dep (topChild a.1) = 1 := by
          have := (hstep _ hta).2; rw [hpa, fin.dep_r] at this; omega
        have hdm : fin.dep (topChild mid.1) = 1 := by
          have := (hstep _ htm).2; rw [hpm, fin.dep_r] at this; omega
        rcases hnc a.1 mid.1 hadj with h | h
        · exact isAncFn_of_eq_dep (isAncFn_trans haa h) ham (hda.trans hdm.symm)
        · exact isAncFn_of_eq_dep haa (isAncFn_trans ham h) (hda.trans hdm.symm)
      exact heq.trans ihq
  have h := hconst p
  rw [htop_self c hcr hpc, htop_self r₁ hr₁_ne hr₁_par] at h
  exact h

private def TCode (k : ℕ) : ℕ → Type
  | 0 => PUnit
  | n + 1 => Multiset (Finset (Bool × ℕ × Fin k)) × Multiset (TCode k n)

private def tcodeLift {k : ℕ} : ∀ (n : ℕ), TCode k n → TCode k (n + 1)
  | 0, _ => (0, 0)
  | n + 1, (a, s) => (a, s.map (tcodeLift n))

private theorem tcodeLift_injective {k : ℕ} :
    ∀ (n : ℕ), Function.Injective (tcodeLift (k := k) n)
  | 0, PUnit.unit, PUnit.unit, _ => rfl
  | n + 1, (a₁, s₁), (a₂, s₂), h => by
    have h1 := (Prod.mk.inj h).1
    have h2 := Multiset.map_injective (tcodeLift_injective n) (Prod.mk.inj h).2
    exact Prod.ext h1 h2

private noncomputable def tpath {W : Type} [DecidableEq W] {H : SimpleGraph W}
    (hH : H.IsTree) (a b : W) : Finset W :=
  (Classical.choose (hH.existsUnique_path a b)).support.toFinset

private theorem mem_tpath_iff {W : Type} [DecidableEq W] {H : SimpleGraph W}
    (hH : H.IsTree) {a b : W} {p : H.Walk a b} (hp : p.IsPath) (x : W) :
    x ∈ tpath hH a b ↔ x ∈ p.support := by
  have hspec := (Classical.choose_spec (hH.existsUnique_path a b)).1
  have heq := (hH.existsUnique_path a b).unique hspec hp
  simp only [tpath, heq, List.mem_toFinset]

private theorem tpath_map {W : Type} [DecidableEq W] {H : SimpleGraph W}
    (hH : H.IsTree) (ψ : H ≃g H) (a b x : W) :
    ψ x ∈ tpath hH (ψ a) (ψ b) ↔ x ∈ tpath hH a b := by
  let p := Classical.choose (hH.existsUnique_path a b)
  have hp : p.IsPath := (Classical.choose_spec (hH.existsUnique_path a b)).1
  have hpm : (p.map ψ.toHom).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hp.support_nodup.map ψ.injective
  have h1 := mem_tpath_iff hH hpm (ψ x)
  change ψ x ∈ tpath hH (ψ a) (ψ b) ↔ ψ x ∈ (p.map ψ.toHom).support at h1
  rw [h1, mem_tpath_iff hH hp, SimpleGraph.Walk.support_map, List.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ => ψ.injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private noncomputable def irec {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V} {T : SimpleGraph I}
    (hT : T.IsTree) {k : ℕ} (c : Sym2 V → Fin k) (z u : I) (ℓ : V) :
    Finset (Bool × ℕ × Fin k) :=
  ((Finset.univ : Finset I).filter (fun y => G.Adj ℓ y.1)).image (fun y =>
    (if y ∈ (tpath hT z u).erase z then true else false, T.dist z y, c s(ℓ, y.1)))

private noncomputable def iLeaf {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V}
    (T : SimpleGraph I) [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (c : Sym2 V → Fin k) (z u : I) :
    Multiset (Finset (Bool × ℕ × Fin k)) :=
  if T.degree u = 1 then
    ((G.neighborFinset u.1).filter (fun ℓ => ℓ ∉ I)).val.map (irec G hT c z u)
  else 0

private noncomputable def iCodeAux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V}
    (T : SimpleGraph I) [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (c : Sym2 V → Fin k) (z : I) : ∀ (fuel : ℕ), Option I → I → TCode k fuel
  | 0, _, _ => PUnit.unit
  | fuel + 1, p, u =>
    (iLeaf G T hT c z u,
      ((T.neighborFinset u).filter (fun v => some v ≠ p)).val.map
        (iCodeAux G T hT c z fuel (some u)))

private noncomputable def iCode {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V}
    (T : SimpleGraph I) [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (c : Sym2 V → Fin k) (z : I) (p : Option I) (u : I) :
    TCode k (Fintype.card I) :=
  iCodeAux G T hT c z (Fintype.card I) p u

private theorem iCodeAux_lift_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V}
    (T : SimpleGraph I) [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (c : Sym2 V → Fin k) (z : I) :
    ∀ (n : ℕ) (p u : I), T.Adj p u →
      (∀ (x : I) (q : T.Walk u x), q.IsPath → p ∉ q.support → q.length < n) →
      tcodeLift n (iCodeAux G T hT c z n (some p) u) =
        iCodeAux G T hT c z (n + 1) (some p) u := by
  intro n
  induction n with
  | zero =>
    intro p u hpu hlen
    exact absurd (hlen u SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil
      (by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]; exact hpu.ne))
      (Nat.not_lt_zero _)
  | succ n ih =>
    intro p u hpu hlen
    simp only [iCodeAux, tcodeLift, Multiset.map_map]
    refine Prod.ext rfl (Multiset.map_congr rfl fun v hv => ?_)
    have hv' := Finset.mem_filter.mp hv
    have huv : T.Adj u v := (T.mem_neighborFinset u v).mp hv'.1
    have hvp : v ≠ p := fun h => hv'.2 (congrArg some h)
    refine ih u v huv fun x q hqp hunot => ?_
    have hcat : (SimpleGraph.Walk.cons huv q).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff huv q).mpr ⟨hqp, hunot⟩
    have hpnot : p ∉ (SimpleGraph.Walk.cons huv q).support := by
      intro hpm
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hpm
      rcases hpm with hpu_eq | hq_mem
      · exact hpu.ne hpu_eq
      · have h1 : (SimpleGraph.Walk.cons hpu.symm SimpleGraph.Walk.nil).IsPath :=
          SimpleGraph.Walk.IsPath.of_adj hpu.symm
        have h2 := hcat.takeUntil (List.mem_cons_of_mem u hq_mem)
        have heq := (hT.existsUnique_path u p).unique h2 h1
        rw [SimpleGraph.Walk.takeUntil_cons hq_mem hpu.ne.symm] at heq
        have hs := congrArg SimpleGraph.Walk.snd heq
        exact hvp (by simpa [SimpleGraph.Walk.snd] using hs)
    have hlt := hlen x (SimpleGraph.Walk.cons huv q) hcat hpnot
    rw [SimpleGraph.Walk.length_cons] at hlt
    omega

private theorem iCode_lift_unfold {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V}
    (T : SimpleGraph I) [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (c : Sym2 V → Fin k) (z p u : I) (hpu : T.Adj p u) :
    tcodeLift (Fintype.card I) (iCode G T hT c z (some p) u) =
      (iLeaf G T hT c z u,
        ((T.neighborFinset u).filter (fun v => v ≠ p)).val.map
          (fun v => iCode G T hT c z (some u) v)) := by
  have hcard : 2 ≤ Fintype.card I := by
    have hle := Finset.card_le_univ ({p, u} : Finset I)
    rw [Finset.card_pair hpu.ne] at hle
    exact hle
  have hstep : tcodeLift (Fintype.card I) (iCode G T hT c z (some p) u) =
      iCodeAux G T hT c z (Fintype.card I + 1) (some p) u := by
    refine iCodeAux_lift_eq G T hT c z (Fintype.card I) p u hpu fun x q hqp _ => ?_
    have hsup := hqp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support] at hsup
    omega
  rw [hstep]
  have hfilt : (T.neighborFinset u).filter (fun v => some v ≠ some p) =
      (T.neighborFinset u).filter (fun v => v ≠ p) :=
    Finset.filter_congr fun _ _ => not_congr Option.some_inj
  simp only [iCodeAux, hfilt, iCode]
  rfl

private theorem iCode_equivariant {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V}
    (T : SimpleGraph I) [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (c : Sym2 V → Fin k)
    (φ : G ≃g G) (hφc : ∀ e ∈ G.edgeSet, c (e.map φ) = c e)
    (ψ : T ≃g T) (hψ : ∀ a : I, (ψ a).1 = φ a.1)
    (z : I) (p : Option I) (u : I) :
    iCode G T hT c (ψ z) (p.map ψ) (ψ u) = iCode G T hT c z p u := by
  have hmemI : ∀ x : V, φ x ∈ I ↔ x ∈ I := by
    intro x
    constructor
    · intro hfx
      let b : I := ⟨φ x, hfx⟩
      have heq : φ (ψ.symm b).1 = φ x := by
        rw [← hψ (ψ.symm b), ψ.apply_symm_apply]
      rw [← φ.injective heq]
      exact (ψ.symm b).2
    · intro hx
      have heq : φ x = (ψ ⟨x, hx⟩).1 := (hψ ⟨x, hx⟩).symm
      rw [heq]
      exact (ψ ⟨x, hx⟩).2
  have hirec : ∀ (u' : I) (ℓ : V),
      irec G hT c (ψ z) (ψ u') (φ ℓ) = irec G hT c z u' ℓ := by
    intro u' ℓ
    unfold irec
    have hfeq : (Finset.univ : Finset I).filter (fun y => G.Adj (φ ℓ) y.1) =
        ((Finset.univ : Finset I).filter (fun y => G.Adj ℓ y.1)).image ψ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hadj
        refine ⟨ψ.symm y, ?_, ψ.apply_symm_apply y⟩
        rw [← φ.map_rel_iff, ← hψ (ψ.symm y), ψ.apply_symm_apply]
        exact hadj
      · rintro ⟨w, hadj, rfl⟩
        rw [hψ w, φ.map_rel_iff]
        exact hadj
    rw [hfeq, Finset.image_image]
    refine Finset.image_congr fun y hy => ?_
    have hadj : G.Adj ℓ y.1 := (Finset.mem_filter.mp hy).2
    have htp : ψ y ∈ (tpath hT (ψ z) (ψ u')).erase (ψ z) ↔ y ∈ (tpath hT z u').erase z := by
      simp only [Finset.mem_erase, ψ.injective.ne_iff, tpath_map]
    have hcol : c s(φ ℓ, (ψ y).1) = c s(ℓ, y.1) := by
      rw [hψ y]
      exact hφc s(ℓ, y.1) hadj
    have hif : (if ψ y ∈ (tpath hT (ψ z) (ψ u')).erase (ψ z) then true else false) =
        (if y ∈ (tpath hT z u').erase z then true else false) := by
      by_cases hm : y ∈ (tpath hT z u').erase z
      · simp only [hm, htp.mpr hm, ↓reduceIte]
      · have hm' : ψ y ∉ (tpath hT (ψ z) (ψ u')).erase (ψ z) := fun h => hm (htp.mp h)
        simp only [hm, hm', ↓reduceIte]
    simp only [Function.comp_apply, hif, iso_dist_eq ψ z y, hcol]
  have hdeg : ∀ u' : I, T.degree (ψ u') = T.degree u' := by
    intro u'
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ => ψ.symm v) ?_
      (fun _ _ _ _ h => ψ.symm.injective h) ?_
    · intro v hv
      rw [T.mem_neighborFinset] at hv ⊢
      have := ψ.symm.map_rel_iff.mpr hv
      rw [ψ.symm_apply_apply] at this
      exact this
    · intro w hw
      refine ⟨ψ w, ?_, ψ.symm_apply_apply w⟩
      rw [T.mem_neighborFinset] at hw ⊢
      exact ψ.map_rel_iff.mpr hw
  have hleaf : ∀ u' : I, iLeaf G T hT c (ψ z) (ψ u') = iLeaf G T hT c z u' := by
    intro u'
    unfold iLeaf
    rw [hdeg u']
    by_cases hd : T.degree u' = 1
    · simp only [hd, ↓reduceIte]
      have hfeq : (G.neighborFinset (ψ u').1).filter (fun ℓ => ℓ ∉ I) =
          ((G.neighborFinset u'.1).filter (fun ℓ => ℓ ∉ I)).map ⟨φ, φ.injective⟩ := by
        ext x
        simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hadj, hxI⟩
          refine ⟨φ.symm x, ⟨?_, ?_⟩, φ.apply_symm_apply x⟩
          · rw [← φ.map_rel_iff, φ.apply_symm_apply, ← hψ u']
            exact hadj
          · intro hmem
            have := (hmemI (φ.symm x)).mpr hmem
            rw [φ.apply_symm_apply] at this
            exact hxI this
        · rintro ⟨ℓ, ⟨hadj, hℓI⟩, rfl⟩
          rw [hψ u', φ.map_rel_iff]
          exact ⟨hadj, fun h => hℓI ((hmemI ℓ).mp h)⟩
      rw [hfeq, Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun ℓ _ => hirec u' ℓ
    · simp only [hd, ↓reduceIte]
  have haux : ∀ (n : ℕ) (q : Option I) (w : I),
      iCodeAux G T hT c (ψ z) n (q.map ψ) (ψ w) = iCodeAux G T hT c z n q w := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ihn =>
      intro q w
      simp only [iCodeAux, hleaf w]
      refine Prod.ext rfl ?_
      have hfeq : (T.neighborFinset (ψ w)).filter (fun v => some v ≠ q.map ψ) =
          ((T.neighborFinset w).filter (fun v => some v ≠ q)).map ⟨ψ, ψ.injective⟩ := by
        ext v
        simp only [Finset.mem_filter, T.mem_neighborFinset, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hadj, hne⟩
          refine ⟨ψ.symm v, ⟨?_, ?_⟩, ψ.apply_symm_apply v⟩
          · have := ψ.symm.map_rel_iff.mpr hadj
            rw [ψ.symm_apply_apply] at this
            exact this
          · intro hEq
            apply hne
            rw [← hEq, Option.map_some, ψ.apply_symm_apply]
        · rintro ⟨y, ⟨hadj, hne⟩, rfl⟩
          refine ⟨ψ.map_rel_iff.mpr hadj, fun hEq => hne ?_⟩
          cases q with
          | none => simp at hEq
          | some q₀ =>
            simp only [Option.map_some, Option.some.injEq] at hEq
            exact congrArg some (ψ.injective hEq)
      rw [hfeq, Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun y _ => ihn (some w) y
  exact haux (Fintype.card I) p u

private theorem iCode_congr_on {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I : Finset V}
    (T : SimpleGraph I) [DecidableRel T.Adj] (hT : T.IsTree)
    {k : ℕ} (c₁ c₂ : Sym2 V → Fin k) (z : I) :
    ∀ (n : ℕ) (p u : I), T.Adj p u →
      (∀ (w : I), (∃ q : T.Walk u w, q.IsPath ∧ p ∉ q.support) → T.degree w = 1 →
        ∀ ℓ ∈ G.neighborFinset w.1, ℓ ∉ I →
          ∀ y : I, G.Adj ℓ y.1 → c₁ s(ℓ, y.1) = c₂ s(ℓ, y.1)) →
      iCodeAux G T hT c₁ z n (some p) u = iCodeAux G T hT c₂ z n (some p) u := by
  intro n
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ihn =>
    intro p u hpu_a hpu_adj_eq
    have hpu_eq : p ≠ u := hpu_a.ne
    have hleaf_eq : iLeaf G T hT c₁ z u = iLeaf G T hT c₂ z u := by
      unfold iLeaf
      by_cases hd : T.degree u = 1
      · simp only [hd, ↓reduceIte]
        refine Multiset.map_congr rfl fun ℓ hℓ => ?_
        have hℓ' := Finset.mem_filter.mp hℓ
        have hreach : ∃ q : T.Walk u u, q.IsPath ∧ p ∉ q.support :=
          ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
            exact hpu_eq⟩
        unfold irec
        refine Finset.image_congr fun y hy => ?_
        have hadj : G.Adj ℓ y.1 := (Finset.mem_filter.mp hy).2
        rw [hpu_adj_eq u hreach hd ℓ hℓ'.1 hℓ'.2 y hadj]
      · simp only [hd, ↓reduceIte]
    simp only [iCodeAux, hleaf_eq]
    refine Prod.ext rfl (Multiset.map_congr rfl fun v hv => ?_)
    have hv' := Finset.mem_filter.mp hv
    have huv : T.Adj u v := (T.mem_neighborFinset u v).mp hv'.1
    have hvp : v ≠ p := fun h => hv'.2 (congrArg some h)
    refine ihn u v huv fun w ⟨q, hqp, hunot⟩ hdw ℓ hℓN hℓI y hℓy => ?_
    have hcat : (SimpleGraph.Walk.cons huv q).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff huv q).mpr ⟨hqp, hunot⟩
    refine hpu_adj_eq w ⟨SimpleGraph.Walk.cons huv q, hcat, ?_⟩ hdw ℓ hℓN hℓI y hℓy
    intro hpm
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hpm
    rcases hpm with hEq | hqm
    · exact hpu_eq hEq
    · have h1 : (SimpleGraph.Walk.cons hpu_a.symm SimpleGraph.Walk.nil).IsPath :=
        SimpleGraph.Walk.IsPath.of_adj hpu_a.symm
      have h2 := hcat.takeUntil (List.mem_cons_of_mem u hqm)
      have heq := (hT.existsUnique_path u p).unique h2 h1
      rw [SimpleGraph.Walk.takeUntil_cons hqm hpu_a.ne.symm] at heq
      have hs := congrArg SimpleGraph.Walk.snd heq
      exact hvp (by simpa [SimpleGraph.Walk.snd] using hs)

/-- **Blue-Trunk DFS Spanning Tree Theorem.** Every finite simple connected graph `G` with
minimum degree `delta >= 2` and maximum degree `Delta <= m ^ delta` (`m >= 2`) admits a
distinguishing `(m + 1)`-edge-colouring `c` together with a blue trunk `I subset of V` on which
the top colour `Fin.last m` forms a tree and outside which `I^c` is a nonempty independent set. -/
theorem exists_distinguishing_of_maxDegree_le_pow (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hconn : G.Connected)
    (hmin : 2 ≤ G.minDegree) (hm : 2 ≤ m) (hmax : G.maxDegree ≤ m ^ G.minDegree) :
    ∃ (c : Sym2 V → Fin (m + 1)) (I : Set V),
      IsDistinguishing G c ∧ HasBlueTrunk G c I := by
  have : Nonempty V := hconn.nonempty
  let δ : ℕ := G.minDegree
  let M : ℕ := m ^ δ
  have hM_ge4 : 4 ≤ M :=
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by omega) hmin
      _ ≤ m ^ δ := Nat.pow_le_pow_left hm δ
  have hdeg_ge : ∀ v : V, δ ≤ G.degree v := G.minDegree_le_degree
  have hdeg_le : ∀ v : V, G.degree v ≤ M := fun v => le_trans (G.degree_le_maxDegree v) hmax
  have hcardV : 3 ≤ Fintype.card V := by
    have hlt := G.minDegree_lt_card
    omega
  obtain ⟨r, r₁, par, dep, hpar_r, hdep_r, hr₁_ne, hr₁_par, hstep, hroot, hnc, hr₁_uniq⟩ :=
    exists_dfs_tree G hconn hcardV
  let isAnc : V → V → Prop := isAncFn par dep
  let : DecidableEq V := Classical.decEq V
  let : DecidableRel isAnc := Classical.decRel isAnc
  let ch : V → Finset V := fun u => Finset.univ.filter (fun v => v ≠ r ∧ par v = u)
  let I : Finset V := Finset.univ.filter (fun u => u = r ∨ (ch u).Nonempty)
  let L : Finset V := Finset.univ \ I
  have hmem_ch : ∀ u v : V, v ∈ ch u ↔ v ≠ r ∧ par v = u := by
    intro u v; simp only [ch, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem_I : ∀ u : V, u ∈ I ↔ u = r ∨ (ch u).Nonempty := by
    intro u; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem_L : ∀ u : V, u ∈ L ↔ u ∉ I := by
    intro u; simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and]
  have hr_I : r ∈ I := (hmem_I r).mpr (Or.inl rfl)
  have hL_iff : ∀ u : V, u ∈ L ↔ u ≠ r ∧ ch u = ∅ := by
    intro u
    rw [hmem_L, hmem_I, not_or, Finset.not_nonempty_iff_eq_empty]
  have hpar_I : ∀ u : V, u ≠ r → par u ∈ I := fun u hur =>
    (hmem_I (par u)).mpr (Or.inr ⟨u, (hmem_ch (par u) u).mpr ⟨hur, rfl⟩⟩)
  have hanc_I : ∀ {a b : V}, isAnc a b → a ≠ b → a ∈ I := by
    intro a b hab hne
    have hlt : dep a < dep b := by
      rcases eq_or_lt_of_le hab.1 with heq | hlt
      · exact absurd (isAncFn_of_eq_dep hab (isAncFn_refl par dep b) heq) hne
      · exact hlt
    let c : V := par^[dep b - dep a - 1] b
    have hpar_c : par c = a := by
      have hsub : dep b - dep a = 1 + (dep b - dep a - 1) := by omega
      have h := hab.2
      rw [hsub, Function.iterate_add_apply, Function.iterate_one] at h
      exact h
    have hcr : c ≠ r := by
      intro hEq
      have hpc : par c = r := hEq ▸ hpar_r
      have har : a = r := hpar_c.symm.trans hpc
      have hiter_dep : ∀ k : ℕ, k ≤ dep b → dep (par^[k] b) = dep b - k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          rw [Function.iterate_succ_apply']
          have hprev := ihk (by omega)
          have hner : par^[k] b ≠ r := fun hr0 => by rw [hr0, hdep_r] at hprev; omega
          have hst := (hstep _ hner).2
          omega
      have hdc := hiter_dep (dep b - dep a - 1) (by omega)
      change dep c = _ at hdc
      rw [hEq, hdep_r, har, hdep_r] at hdc
      omega
    exact hpar_c ▸ hpar_I c hcr
  have hI_anc_closed : ∀ {a b : V}, b ∈ I → isAnc a b → a ∈ I := by
    intro a b hb hab
    by_cases heq : a = b
    · exact heq ▸ hb
    · exact hanc_I hab heq
  have hL_nonempty : L.Nonempty := by
    obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ dep Finset.univ_nonempty
    refine ⟨v, (hL_iff v).mpr ⟨?_, Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_⟩⟩
    · intro hvr
      have h1 := hv r₁ (Finset.mem_univ r₁)
      have h2 := (hstep r₁ hr₁_ne).2
      rw [hvr, hdep_r] at h1
      rw [hr₁_par, hdep_r] at h2
      omega
    · obtain ⟨hwr, hpw⟩ := (hmem_ch v w).mp hw
      have h1 := hv w (Finset.mem_univ w)
      have h2 := (hstep w hwr).2
      rw [hpw] at h2
      omega
  have hL_indep : ∀ ⦃u v : V⦄, u ∉ I → v ∉ I → ¬G.Adj u v := by
    intro u v hu hv hadj
    rcases hnc u v hadj with h | h
    · exact hu (hanc_I h hadj.ne)
    · exact hv (hanc_I h hadj.ne.symm)
  have hL_nbr_anc : ∀ {ℓ y : V}, ℓ ∈ L → G.Adj ℓ y → y ∈ I ∧ isAnc y ℓ ∧ y ≠ ℓ := by
    intro ℓ y hℓ hadj
    have hne : y ≠ ℓ := hadj.ne.symm
    rcases hnc ℓ y hadj with h | h
    · exact absurd (hanc_I h hadj.ne) ((hmem_L ℓ).mp hℓ)
    · exact ⟨hanc_I h hne, h, hne⟩
  have hL_nbr_dep_inj : ∀ {ℓ y₁ y₂ : V}, ℓ ∈ L → G.Adj ℓ y₁ → G.Adj ℓ y₂ →
      dep y₁ = dep y₂ → y₁ = y₂ := fun hℓ h1 h2 hd =>
    isAncFn_of_eq_dep (hL_nbr_anc hℓ h1).2.1 (hL_nbr_anc hℓ h2).2.1 hd
  have hcardI_ge : δ ≤ I.card := by
    obtain ⟨ℓ, hℓ⟩ := hL_nonempty
    have hsub : G.neighborFinset ℓ ⊆ I := fun y hy =>
      (hL_nbr_anc hℓ ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).1
    exact le_trans (hdeg_ge ℓ) (by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub)
  have hr_ch : ch r = {r₁} := by
    ext v
    rw [hmem_ch, Finset.mem_singleton]
    exact ⟨fun ⟨hvr, hpv⟩ => hr₁_uniq v hvr hpv, fun h => h ▸ ⟨hr₁_ne, hr₁_par⟩⟩
  have hr₁_I : r₁ ∈ I := by
    by_contra hr₁_not
    have hr₁_L : r₁ ∈ L := (hmem_L r₁).mpr hr₁_not
    have hsub : G.neighborFinset r₁ ⊆ {r} := by
      intro y hy
      obtain ⟨-, hya, hne⟩ := hL_nbr_anc hr₁_L ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
      have hdr₁ : dep r₁ = 1 := by
        have := (hstep r₁ hr₁_ne).2; rw [hr₁_par, hdep_r] at this; omega
      have hdy : dep y = 0 := by
        have hyle := hya.1
        rcases eq_or_lt_of_le hyle with heq | hlt
        · exact absurd (isAncFn_of_eq_dep hya (isAncFn_refl par dep r₁) heq) hne
        · omega
      rw [Finset.mem_singleton]
      by_contra hyr
      have := (hstep y hyr).2
      omega
    have hle1 : G.degree r₁ ≤ 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
    have := hdeg_ge r₁
    omega
  let chI : V → Finset V := fun u => (ch u).filter (fun v => v ∈ I)
  let chL : V → Finset V := fun u => (ch u).filter (fun v => v ∈ L)
  let leavesInt : Finset V := I.filter (fun w => w ≠ r ∧ chI w = ∅)
  have hr_chI : chI r = {r₁} := by
    ext v
    simp only [chI, Finset.mem_filter, hr_ch, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hr₁_I⟩⟩
  have hr_chL : chL r = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun v => ?_
    simp only [chL, Finset.mem_filter, hr_ch, Finset.mem_singleton, not_and]
    intro hvr
    rw [hvr]
    exact fun h => ((hmem_L r₁).mp h) hr₁_I
  have hch_card_lt : ∀ u : V, u ≠ r → (ch u).card < M := by
    intro u hur
    have hsub : insert (par u) (ch u) ⊆ G.neighborFinset u := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hv with rfl | hvc
      · exact (hstep u hur).1.symm
      · obtain ⟨hvr, hpv⟩ := (hmem_ch u v).mp hvc
        exact hpv ▸ (hstep v hvr).1
    have hnot : par u ∉ ch u := by
      intro hmem
      obtain ⟨hpr, hpp⟩ := (hmem_ch u (par u)).mp hmem
      have h1 := (hstep u hur).2
      have h2 := (hstep (par u) hpr).2
      rw [hpp] at h2
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := hdeg_le u
    omega
  have hchI_lt : ∀ u : V, u ≠ r → (chI u).card < M := fun u hur =>
    lt_of_le_of_lt (Finset.card_filter_le _ _) (hch_card_lt u hur)
  have hchL_lt : ∀ u : V, u ≠ r → (chL u).card < M := fun u hur =>
    lt_of_le_of_lt (Finset.card_filter_le _ _) (hch_card_lt u hur)
  have hleafInt_chL_pos : ∀ {w : V}, w ∈ leavesInt → 0 < (chL w).card := by
    intro w hw
    have hw' := Finset.mem_filter.mp hw
    rcases (hmem_I w).mp hw'.1 with rfl | ⟨v, hv⟩
    · exact absurd rfl hw'.2.1
    · refine Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, (hmem_L v).mpr fun hvI => ?_⟩⟩
      have : v ∈ chI w := Finset.mem_filter.mpr ⟨hv, hvI⟩
      rw [hw'.2.2] at this
      exact Finset.notMem_empty v this
  have hleafInt_chL_eq : ∀ {w : V}, w ∈ leavesInt →
      chL w = (G.neighborFinset w).filter (fun ℓ => ℓ ∈ L) := by
    intro w hw
    have hw' := Finset.mem_filter.mp hw
    ext ℓ
    simp only [chL, Finset.mem_filter, hmem_ch, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨hℓr, hpℓ⟩, hℓL⟩
      exact ⟨hpℓ ▸ (hstep ℓ hℓr).1, hℓL⟩
    · rintro ⟨hadj, hℓL⟩
      have hℓr : ℓ ≠ r := ((hL_iff ℓ).mp hℓL).1
      refine ⟨⟨hℓr, ?_⟩, hℓL⟩
      obtain ⟨-, hwa, hwne⟩ := hL_nbr_anc hℓL hadj.symm
      have hpI : par ℓ ∈ I := hpar_I ℓ hℓr
      have hwa' : isAnc w (par ℓ) := isAncFn_strict_to_par (hstep ℓ hℓr).2 hwa hwne
      by_contra hne
      have hlt : dep w < dep (par ℓ) := by
        rcases eq_or_lt_of_le hwa'.1 with heq | hlt
        · exact absurd (isAncFn_of_eq_dep hwa' (isAncFn_refl par dep (par ℓ)) heq).symm hne
        · exact hlt
      let c : V := par^[dep (par ℓ) - dep w - 1] (par ℓ)
      have hpc : par c = w := by
        have hsub : dep (par ℓ) - dep w = 1 + (dep (par ℓ) - dep w - 1) := by omega
        have h := hwa'.2
        rw [hsub, Function.iterate_add_apply, Function.iterate_one] at h
        exact h
      have hc_anc : isAnc c (par ℓ) := by
        have hiter : ∀ k : ℕ, k ≤ dep (par ℓ) → dep (par^[k] (par ℓ)) = dep (par ℓ) - k := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ihk =>
            intro hk
            rw [Function.iterate_succ_apply']
            have hp := ihk (by omega)
            have hnr : par^[k] (par ℓ) ≠ r := fun h0 => by rw [h0, hdep_r] at hp; omega
            have hs := (hstep _ hnr).2
            omega
        have hdc : dep c = dep w + 1 := by
          have := hiter (dep (par ℓ) - dep w - 1) (by omega)
          change dep c = _ at this
          omega
        refine ⟨by omega, ?_⟩
        have hsub : dep (par ℓ) - dep c = dep (par ℓ) - dep w - 1 := by omega
        rw [hsub]
      have hcr : c ≠ r := fun h0 => by
        rw [h0, hpar_r] at hpc
        exact hw'.2.1 hpc.symm
      have hcI : c ∈ I := hI_anc_closed hpI hc_anc
      have hmem : c ∈ chI w := Finset.mem_filter.mpr ⟨(hmem_ch w c).mpr ⟨hcr, hpc⟩, hcI⟩
      rw [hw'.2.2] at hmem
      exact Finset.notMem_empty c hmem
  let T : SimpleGraph I :=
    { Adj := fun a b => (a.1 ≠ r ∧ par a.1 = b.1) ∨ (b.1 ≠ r ∧ par b.1 = a.1)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => by
        have h1 : a.1 ≠ r ∧ par a.1 = a.1 := by rcases h with h | h <;> exact h
        have h2 := (hstep a.1 h1.1).2
        rw [h1.2] at h2
        omega⟩ }
  let : DecidableRel T.Adj := Classical.decRel T.Adj
  let rI : I := ⟨r, hr_I⟩
  let r₁I : I := ⟨r₁, hr₁_I⟩
  let parI : I → I := fun a =>
    if ha : a.1 = r then rI else ⟨par a.1, hpar_I a.1 ha⟩
  have hT_adj_parI : ∀ a : I, a ≠ rI → T.Adj (parI a) a := by
    intro a har
    have ha : a.1 ≠ r := fun h => har (Subtype.ext h)
    refine Or.inr ⟨ha, ?_⟩
    simp only [parI, ha, ↓reduceDIte]
  have hT_le_G : ∀ a b : I, T.Adj a b → G.Adj a.1 b.1 := by
    intro a b hab
    rcases hab with ⟨ha, hpa⟩ | ⟨hb, hpb⟩
    · exact (hpa ▸ (hstep a.1 ha).1).symm
    · exact hpb ▸ (hstep b.1 hb).1
  have hanc_path : ∀ (a b : I), isAnc a.1 b.1 →
      ∃ p : T.Walk a b, p.IsPath ∧ p.length = dep b.1 - dep a.1 ∧
        ∀ x : I, x ∈ p.support ↔ isAnc a.1 x.1 ∧ isAnc x.1 b.1 := by
    intro a b hab
    have hind : ∀ (d : ℕ) (u : I), isAnc a.1 u.1 → dep u.1 - dep a.1 = d →
        ∃ p : T.Walk a u, p.IsPath ∧ p.length = d ∧
          ∀ x : I, x ∈ p.support ↔ isAnc a.1 x.1 ∧ isAnc x.1 u.1 := by
      intro d
      induction d with
      | zero =>
        intro u hau hd
        have heq : a = u := Subtype.ext (isAncFn_of_eq_dep hau (isAncFn_refl par dep u.1) (by
          have := hau.1; omega))
        subst heq
        refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun x => ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
        exact ⟨fun h => h ▸ ⟨isAncFn_refl _ _ _, isAncFn_refl _ _ _⟩,
          fun ⟨h1, h2⟩ => Subtype.ext (isAncFn_antisymm h2 h1)⟩
      | succ d ihd =>
        intro u hau hd
        have hne : a.1 ≠ u.1 := fun h => by rw [h] at hd; omega
        have hur : u.1 ≠ r := fun h => by
          have := hau.1; rw [h, hdep_r] at hd this; omega
        have hdu := (hstep u.1 hur).2
        let pu : I := parI u
        have hpu_val : pu.1 = par u.1 := by simp only [pu, parI, hur, ↓reduceDIte]
        have hapu : isAnc a.1 pu.1 := by
          rw [hpu_val]; exact isAncFn_strict_to_par hdu hau hne
        obtain ⟨q, hqp, hql, hqs⟩ := ihd pu hapu (by rw [hpu_val]; omega)
        have hadj : T.Adj pu u := hT_adj_parI u (fun h => hur (congrArg Subtype.val h))
        have hunot : u ∉ q.support := fun hm => by
          have := ((hqs u).mp hm).2.1
          rw [hpu_val] at this; omega
        refine ⟨q.concat hadj, hqp.concat hunot hadj, by
          rw [SimpleGraph.Walk.length_concat, hql], fun x => ?_⟩
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, hqs x]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · refine ⟨h1, isAncFn_trans h2 ?_⟩
            rw [hpu_val]; exact isAncFn_par hdu
          · exact ⟨hau, isAncFn_refl _ _ _⟩
        · rintro ⟨h1, h2⟩
          by_cases hxu : x = u
          · exact Or.inr hxu
          · refine Or.inl ⟨h1, ?_⟩
            rw [hpu_val]
            exact isAncFn_strict_to_par hdu h2 (fun h => hxu (Subtype.ext h))
    exact hind (dep b.1 - dep a.1) b hab rfl
  have hT_tree : T.IsTree := by
    have : Nonempty I := ⟨rI⟩
    refine ⟨SimpleGraph.Connected.mk fun a b => ?_, ?_⟩
    · obtain ⟨pa, -, -, -⟩ := hanc_path rI a (hroot a.1)
      obtain ⟨pb, -, -, -⟩ := hanc_path rI b (hroot b.1)
      exact ⟨pa.reverse.append pb⟩
    · intro v₀ c hc
      obtain ⟨u, hu_mem, hu_max⟩ :=
        Finset.exists_max_image c.support.toFinset (fun x : I => dep x.1)
          ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
      have hu_sup : u ∈ c.support := List.mem_toFinset.mp hu_mem
      let c' : T.Walk u u := c.rotate u hu_sup
      have hrot : c'.IsCycle := hc.rotate hu_sup
      have hsup_sub : ∀ x ∈ c'.support, dep x.1 ≤ dep u.1 := fun x hx =>
        hu_max x (List.mem_toFinset.mpr ((c.mem_support_rotate_iff u hu_sup).mp hx))
      have hnn : ¬c'.Nil := hrot.not_nil
      have h1 : T.Adj u c'.snd := c'.adj_snd hnn
      have h2 : T.Adj c'.penultimate u := c'.adj_penultimate hnn
      have hs_le : dep c'.snd.1 ≤ dep u.1 :=
        hsup_sub c'.snd (c'.getVert_mem_support 1)
      have hp_le : dep c'.penultimate.1 ≤ dep u.1 :=
        hsup_sub c'.penultimate (c'.getVert_mem_support (c'.length - 1))
      have hs_eq : c'.snd.1 = par u.1 := by
        rcases h1 with ⟨hur, hpu⟩ | ⟨hsr, hps⟩
        · exact hpu.symm
        · have := (hstep c'.snd.1 hsr).2; rw [hps] at this; omega
      have hp_eq : c'.penultimate.1 = par u.1 := by
        rcases h2 with ⟨hpr, hpp⟩ | ⟨hur, hpu⟩
        · have := (hstep c'.penultimate.1 hpr).2; rw [hpp] at this; omega
        · exact hpu.symm
      exact hrot.snd_ne_penultimate (Subtype.ext (hs_eq.trans hp_eq.symm))
  have hT_deg_r : T.degree rI = 1 := by
    have hnb : T.neighborFinset rI = {r₁I} := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, T]
      constructor
      · rintro (⟨hrr, -⟩ | ⟨hvr, hpv⟩)
        · exact absurd rfl hrr
        · exact Subtype.ext (hr₁_uniq v.1 hvr hpv)
      · rintro rfl
        exact Or.inr ⟨hr₁_ne, hr₁_par⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hT_deg_one_iff : ∀ u : I, T.degree u = 1 ↔ u = rI ∨ u.1 ∈ leavesInt := by
    intro u
    by_cases hur : u = rI
    · subst hur
      exact ⟨fun _ => Or.inl rfl, fun _ => hT_deg_r⟩
    · have hu_ne : u.1 ≠ r := fun h => hur (Subtype.ext h)
      have hnb : (T.neighborFinset u).erase (parI u) =
          (chI u.1).attach.map ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
            fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩ := by
        ext v
        simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_map,
          Finset.mem_attach, true_and]
        constructor
        · rintro ⟨hvne, ⟨-, hpu⟩ | ⟨hvr, hpv⟩⟩
          · exact absurd
              (Subtype.ext (by simp only [parI, hu_ne, ↓reduceDIte]; exact hpu.symm)) hvne
          · exact ⟨⟨v.1, Finset.mem_filter.mpr ⟨(hmem_ch u.1 v.1).mpr ⟨hvr, hpv⟩, v.2⟩⟩, rfl⟩
        · rintro ⟨⟨x, hx⟩, rfl⟩
          have hx' := (hmem_ch u.1 x).mp (Finset.mem_filter.mp hx).1
          refine ⟨fun hEq => ?_, Or.inr hx'⟩
          have h1 := (hstep u.1 hu_ne).2
          have h2 := (hstep x hx'.1).2
          have hxp : x = par u.1 := by
            have := congrArg Subtype.val hEq
            simp only [parI, hu_ne, ↓reduceDIte] at this
            exact this
          rw [hx'.2] at h2; rw [← hxp] at h1; omega
      have hp_mem : parI u ∈ T.neighborFinset u :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hT_adj_parI u hur).symm
      have hdeg_eq : T.degree u = (chI u.1).card + 1 := by
        have hc := congrArg Finset.card hnb
        rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem hp_mem,
          SimpleGraph.card_neighborFinset_eq_degree] at hc
        have hpos : 1 ≤ T.degree u := (hT_adj_parI u hur).degree_pos_right
        omega
      simp only [hur, false_or, leavesInt, Finset.mem_filter, u.2, true_and, hdeg_eq]
      exact ⟨fun h => ⟨hu_ne, Finset.card_eq_zero.mp (by omega)⟩, fun h => by rw [h.2]; rfl⟩
  have hT_walk_desc : ∀ {u x : I}, u ≠ rI →
      (∃ q : T.Walk u x, q.IsPath ∧ parI u ∉ q.support) → isAnc u.1 x.1 := by
    intro u x hur ⟨q, _, hpnot⟩
    have hu_ne : u.1 ≠ r := fun h => hur (Subtype.ext h)
    have hpu_val : (parI u).1 = par u.1 := by simp only [parI, hu_ne, ↓reduceDIte]
    have hwalk : ∀ (n : ℕ) {a : I} (w : T.Walk a u), w.length = n → parI u ∉ w.support →
        (∀ y ∈ w.support, isAnc u.1 y.1) := by
      intro n
      induction n with
      | zero =>
        intro a w hlen _ y hy
        cases w with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
          exact hy ▸ isAncFn_refl _ _ _
        | cons _ _ => simp at hlen
      | succ n ihn =>
        intro a w hlen hnp
        cases w with
        | nil => simp at hlen
        | @cons _ b _ hab rest =>
          simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnp
          have hrec := ihn rest hlen hnp.2
          have hub : isAnc u.1 b.1 := hrec b rest.start_mem_support
          have hua : isAnc u.1 a.1 := by
            rcases hab with ⟨har, hpa⟩ | ⟨hbr, hpb⟩
            · refine isAncFn_trans hub ?_
              rw [← hpa]; exact isAncFn_par (hstep a.1 har).2
            · by_cases hub_eq : u = b
              · have hpbu : par u.1 = a.1 := hub_eq ▸ hpb
                exact absurd (Subtype.ext (hpu_val.trans hpbu)) hnp.1
              · rw [← hpb]
                exact isAncFn_strict_to_par (hstep b.1 hbr).2 hub (fun h => hub_eq (Subtype.ext h))
          intro y hy
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
          rcases hy with rfl | hrest
          · exact hua
          · exact hrec y hrest
    exact hwalk q.reverse.length q.reverse rfl
      (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hpnot) x
      q.reverse.start_mem_support
  have hT_walk_nondesc : ∀ {u x : I}, u ≠ rI →
      (∃ q : T.Walk (parI u) x, q.IsPath ∧ u ∉ q.support) → ¬isAnc u.1 x.1 := by
    intro u x hur ⟨q, hqp, hunot⟩ hux
    obtain ⟨p, hpp, -, hps⟩ := hanc_path u x hux
    have hpu : T.Adj (parI u) u := hT_adj_parI u hur
    have hpnot : parI u ∉ p.support := fun hm => by
      have hu_ne : u.1 ≠ r := fun h => hur (Subtype.ext h)
      have h1 := ((hps (parI u)).mp hm).1.1
      have h2 := (hstep u.1 hu_ne).2
      simp only [parI, hu_ne, ↓reduceDIte] at h1
      omega
    have hcat : (SimpleGraph.Walk.cons hpu p).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hpu p).mpr ⟨hpp, hpnot⟩
    have heq : q = SimpleGraph.Walk.cons hpu p :=
      (hT_tree.existsUnique_path (parI u) x).unique hqp hcat
    refine hunot ?_
    rw [heq, SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem _ p.start_mem_support
  have hkey_inj : ∀ {z w : I}, isAnc z.1 w.1 → z ≠ w → w.1 ∈ leavesInt →
      ∀ ℓ ∈ chL w.1, ∀ (y₁ y₂ : I), G.Adj ℓ y₁.1 → G.Adj ℓ y₂.1 →
        (if y₁ ∈ (tpath hT_tree z w).erase z then true else false) =
          (if y₂ ∈ (tpath hT_tree z w).erase z then true else false) →
        T.dist z y₁ = T.dist z y₂ → y₁ = y₂ := by
    intro z w hzw _ _ ℓ hℓ y₁ y₂ hy₁ hy₂ hbool hdist
    have hℓ' := Finset.mem_filter.mp hℓ
    obtain ⟨hℓr, hpℓ⟩ := (hmem_ch w.1 ℓ).mp hℓ'.1
    have hℓL : ℓ ∈ L := hℓ'.2
    have hanc_w : ∀ y : I, G.Adj ℓ y.1 → isAnc y.1 w.1 := fun y hy => by
      obtain ⟨-, hya, hne⟩ := hL_nbr_anc hℓL hy
      have := isAncFn_strict_to_par (hstep ℓ hℓr).2 hya hne
      rw [hpℓ] at this
      exact this
    obtain ⟨pzw, hpzw, -, hszw⟩ := hanc_path z w hzw
    have hclass : ∀ y : I, G.Adj ℓ y.1 →
        (y ∈ (tpath hT_tree z w).erase z ∧ isAnc z.1 y.1 ∧ T.dist z y = dep y.1 - dep z.1) ∨
        (y ∉ (tpath hT_tree z w).erase z ∧ isAnc y.1 z.1 ∧ T.dist z y = dep z.1 - dep y.1) := by
      intro y hy
      have hyw := hanc_w y hy
      rcases isAncFn_comparable hzw hyw with hzy | hyz
      · by_cases hyz_eq : y = z
        · subst hyz_eq
          exact Or.inr ⟨Finset.notMem_erase y _, isAncFn_refl _ _ _, by simp⟩
        · obtain ⟨pzy, hpzy, hlzy, -⟩ := hanc_path z y hzy
          refine Or.inl ⟨Finset.mem_erase.mpr ⟨hyz_eq, ?_⟩, hzy,
            (tree_path_length_eq_dist hT_tree hpzy).symm.trans hlzy⟩
          rw [mem_tpath_iff hT_tree hpzw]
          exact (hszw y).mpr ⟨hzy, hyw⟩
      · obtain ⟨pyz, hpyz, hlyz, -⟩ := hanc_path y z hyz
        refine Or.inr ⟨fun hm => ?_, hyz, by
          rw [SimpleGraph.dist_comm]
          exact (tree_path_length_eq_dist hT_tree hpyz).symm.trans hlyz⟩
        have hm' := Finset.mem_erase.mp hm
        rw [mem_tpath_iff hT_tree hpzw] at hm'
        exact hm'.1 (Subtype.ext (isAncFn_antisymm hyz ((hszw y).mp hm'.2).1))
    rcases hclass y₁ hy₁ with ⟨hm1, ha1, hd1⟩ | ⟨hm1, ha1, hd1⟩ <;>
      rcases hclass y₂ hy₂ with ⟨hm2, ha2, hd2⟩ | ⟨hm2, ha2, hd2⟩
    · have hdeq : dep y₁.1 = dep y₂.1 := by
        have := ha1.1; have := ha2.1; omega
      exact Subtype.ext (hL_nbr_dep_inj hℓL hy₁ hy₂ hdeq)
    · simp only [hm1, hm2, ↓reduceIte] at hbool
      exact absurd hbool Bool.noConfusion
    · simp only [hm1, hm2, ↓reduceIte] at hbool
      exact absurd hbool Bool.noConfusion
    · have hdeq : dep y₁.1 = dep y₂.1 := by
        have := ha1.1; have := ha2.1; omega
      exact Subtype.ext (hL_nbr_dep_inj hℓL hy₁ hy₂ hdeq)
  let mkEdge : (V → V → V → Fin m) → V → V → Fin (m + 1) := fun f a b =>
    if ha : a ∈ I then
      if hb : b ∈ I then
        if T.Adj ⟨a, ha⟩ ⟨b, hb⟩ then Fin.last m else 0
      else (f (par b) b a).castSucc
    else
      if b ∈ I then (f (par a) a b).castSucc else 0
  have hmkEdge_symm : ∀ f a b, mkEdge f a b = mkEdge f b a := by
    intro f a b
    unfold mkEdge
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · simp only [ha, hb, ↓reduceDIte]
      by_cases ht : T.Adj ⟨a, ha⟩ ⟨b, hb⟩
      · simp only [ht, ht.symm, ↓reduceIte]
      · have ht' : ¬T.Adj ⟨b, hb⟩ ⟨a, ha⟩ := fun h => ht h.symm
        simp only [ht, ht', ↓reduceIte]
    · simp only [ha, hb, ↓reduceDIte, ↓reduceIte]
    · simp only [ha, hb, ↓reduceDIte, ↓reduceIte]
    · simp only [ha, hb, ↓reduceDIte, ↓reduceIte]
  let mkCol : (V → V → V → Fin m) → Sym2 V → Fin (m + 1) :=
    fun f => Sym2.lift ⟨mkEdge f, hmkEdge_symm f⟩
  have hmkCol_leaf : ∀ f {u ℓ y : V}, ℓ ∈ chL u → y ∈ I →
      mkCol f s(ℓ, y) = (f u ℓ y).castSucc := by
    intro f u ℓ y hℓ hy
    have hℓ' := Finset.mem_filter.mp hℓ
    have hpℓ : par ℓ = u := ((hmem_ch u ℓ).mp hℓ'.1).2
    have hℓI : ℓ ∉ I := (hmem_L ℓ).mp hℓ'.2
    simp only [mkCol, Sym2.lift_mk, mkEdge, hℓI, hy, ↓reduceDIte, ↓reduceIte, hpℓ]
  have hmkCol_blue_iff : ∀ f {a b : V}, G.Adj a b →
      (mkCol f s(a, b) = Fin.last m ↔ ∃ (ha : a ∈ I) (hb : b ∈ I), T.Adj ⟨a, ha⟩ ⟨b, hb⟩) := by
    intro f a b _
    have hcast_ne : ∀ x : Fin m, x.castSucc ≠ Fin.last m := fun x h =>
      Nat.ne_of_lt x.2 (congrArg Fin.val h)
    have h0_ne : (0 : Fin (m + 1)) ≠ Fin.last m := fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_last] at this
      omega
    simp only [mkCol, Sym2.lift_mk, mkEdge]
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · simp only [ha, hb, ↓reduceDIte, exists_true_left]
      by_cases ht : T.Adj ⟨a, ha⟩ ⟨b, hb⟩
      · simp only [ht, ↓reduceIte]
      · simp only [ht, ↓reduceIte, h0_ne]
    · simp only [ha, hb, ↓reduceDIte]
      exact ⟨fun h => False.elim (hcast_ne _ h), fun ⟨_, hb', _⟩ => False.elim hb'⟩
    · simp only [ha, hb, ↓reduceDIte]
      exact ⟨fun h => False.elim (hcast_ne _ h), fun ⟨ha', _, _⟩ => False.elim ha'⟩
    · simp only [ha, hb, ↓reduceDIte]
      exact ⟨fun h => False.elim (h0_ne h), fun ⟨ha', _, _⟩ => False.elim ha'⟩
  have hblueTrunk : ∀ f, HasBlueTrunk G (mkCol f) (I : Set V) := by
    intro f
    obtain ⟨ℓ₀, hℓ₀⟩ := hL_nonempty
    refine ⟨⟨ℓ₀, (hmem_L ℓ₀).mp hℓ₀⟩, ?_, ?_, ?_⟩
    · intro u v hu hv
      exact hL_indep hu hv
    · let iso : T ≃g (colorSubgraph G (mkCol f) (Fin.last m)).induce (I : Set V) :=
        { toFun := fun a => ⟨a.1, a.2⟩
          invFun := fun a => ⟨a.1, a.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by
            intro a b
            change (G.Adj a.1 b.1 ∧ mkCol f s(a.1, b.1) = Fin.last m) ↔ T.Adj a b
            constructor
            · rintro ⟨hadj, hcol⟩
              obtain ⟨_, _, ht⟩ := (hmkCol_blue_iff f hadj).mp hcol
              exact ht
            · intro ht
              have hadj := hT_le_G a b ht
              exact ⟨hadj, (hmkCol_blue_iff f hadj).mpr ⟨a.2, b.2, ht⟩⟩ }
      exact iso.isTree_iff.mp hT_tree
    · intro u v hadj hcol
      obtain ⟨hu, hv, -⟩ := (hmkCol_blue_iff f hadj).mp hcol
      exact ⟨hu, hv⟩
  have haut_restrict : ∀ f (φ : G ≃g G),
      (∀ e ∈ G.edgeSet, mkCol f (e.map φ) = mkCol f e) →
      ∃ ψ : T ≃g T, ∀ a : I, (ψ a).1 = φ a.1 := by
    intro f φ hφc
    have hpres_blue : ∀ a b : V,
        (G.Adj (φ a) (φ b) ∧ mkCol f s(φ a, φ b) = Fin.last m) ↔
          (G.Adj a b ∧ mkCol f s(a, b) = Fin.last m) := by
      intro a b
      constructor
      · rintro ⟨hadj, hcol⟩
        have hab : G.Adj a b := φ.map_rel_iff.mp hadj
        have hc : mkCol f (s(a, b).map φ) = mkCol f s(a, b) := hφc s(a, b) hab
        rw [Sym2.map_mk] at hc
        exact ⟨hab, hc.symm.trans hcol⟩
      · rintro ⟨hab, hcol⟩
        have hc : mkCol f (s(a, b).map φ) = mkCol f s(a, b) := hφc s(a, b) hab
        rw [Sym2.map_mk] at hc
        exact ⟨φ.map_rel_iff.mpr hab, hc.trans hcol⟩
    have hI_has_blue : ∀ x : V,
        x ∈ I ↔ ∃ y : V, G.Adj x y ∧ mkCol f s(x, y) = Fin.last m := by
      intro x
      constructor
      · intro hx
        by_cases hxr : x = r
        · subst hxr
          have ht : T.Adj rI r₁I := Or.inr ⟨hr₁_ne, hr₁_par⟩
          have hadj := hT_le_G rI r₁I ht
          exact ⟨r₁, hadj, (hmkCol_blue_iff f hadj).mpr ⟨hr_I, hr₁_I, ht⟩⟩
        · have ht : T.Adj (parI ⟨x, hx⟩) ⟨x, hx⟩ := hT_adj_parI ⟨x, hx⟩ (fun h =>
            hxr (congrArg Subtype.val h))
          have hadj := hT_le_G _ _ ht.symm
          exact ⟨(parI ⟨x, hx⟩).1, hadj, (hmkCol_blue_iff f hadj).mpr ⟨hx, _, ht.symm⟩⟩
      · rintro ⟨y, hadj, hcol⟩
        obtain ⟨hx, -, -⟩ := (hmkCol_blue_iff f hadj).mp hcol
        exact hx
    have hmapI : ∀ a : I, φ a.1 ∈ I := by
      intro a
      obtain ⟨y, hadj, hcol⟩ := (hI_has_blue a.1).mp a.2
      exact (hI_has_blue (φ a.1)).mpr ⟨φ y, (hpres_blue a.1 y).mpr ⟨hadj, hcol⟩⟩
    have hmapI_inv : ∀ a : I, φ.symm a.1 ∈ I := by
      intro a
      obtain ⟨y, hadj, hcol⟩ := (hI_has_blue a.1).mp a.2
      refine (hI_has_blue (φ.symm a.1)).mpr ⟨φ.symm y, (hpres_blue _ _).mp ?_⟩
      rw [φ.apply_symm_apply, φ.apply_symm_apply]
      exact ⟨hadj, hcol⟩
    refine ⟨{
      toFun := fun a => ⟨φ a.1, hmapI a⟩
      invFun := fun a => ⟨φ.symm a.1, hmapI_inv a⟩
      left_inv := fun a => Subtype.ext (φ.symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext (φ.apply_symm_apply a.1)
      map_rel_iff' := by
        intro a b
        constructor
        · intro ht
          have hadj := hT_le_G ⟨φ a.1, hmapI a⟩ ⟨φ b.1, hmapI b⟩ ht
          have hcol := (hmkCol_blue_iff f hadj).mpr ⟨hmapI a, hmapI b, ht⟩
          obtain ⟨hab, hcb⟩ := (hpres_blue a.1 b.1).mp ⟨hadj, hcol⟩
          obtain ⟨_, _, ht'⟩ := (hmkCol_blue_iff f hab).mp hcb
          exact ht'
        · intro ht
          have hadj := hT_le_G a b ht
          have hcol := (hmkCol_blue_iff f hadj).mpr ⟨a.2, b.2, ht⟩
          obtain ⟨hab, hcb⟩ := (hpres_blue a.1 b.1).mpr ⟨hadj, hcol⟩
          obtain ⟨_, _, ht'⟩ := (hmkCol_blue_iff f hab).mp hcb
          exact ht' }, fun _ => rfl⟩
  let LeafInj : V → (V → V → V → Fin m) → Prop := fun u f =>
    ∀ ℓ₁ ∈ chL u, ∀ ℓ₂ ∈ chL u, G.neighborFinset ℓ₁ = G.neighborFinset ℓ₂ →
      (∀ y ∈ G.neighborFinset ℓ₁, f u ℓ₁ y = f u ℓ₂ y) → ℓ₁ = ℓ₂
  have hfinish_aut : ∀ f, (∀ u ∈ I, LeafInj u f) →
      (∀ (φ : G ≃g G), (∀ e ∈ G.edgeSet, mkCol f (e.map φ) = mkCol f e) →
        ∀ u ∈ I, φ u = u) →
      IsDistinguishing G (mkCol f) := by
    intro f hlinj hfixI φ hφc
    ext x
    change φ x = x
    by_cases hxI : x ∈ I
    · exact hfixI φ hφc x hxI
    · have hxL : x ∈ L := (hmem_L x).mpr hxI
      have hfxI : φ x ∉ I := fun h => by
        have hfx : φ (φ x) = φ x := hfixI φ hφc (φ x) h
        exact hxI (φ.injective hfx ▸ h)
      have hfxL : φ x ∈ L := (hmem_L (φ x)).mpr hfxI
      have hnb_eq : G.neighborFinset (φ x) = G.neighborFinset x := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset]
        constructor
        · intro hadj
          have hyI : y ∈ I := (hL_nbr_anc hfxL hadj).1
          rw [← hfixI φ hφc y hyI, φ.map_rel_iff] at hadj
          exact hadj
        · intro hadj
          have hyI : y ∈ I := (hL_nbr_anc hxL hadj).1
          rw [← hfixI φ hφc y hyI, φ.map_rel_iff]
          exact hadj
      have hxr : x ≠ r := ((hL_iff x).mp hxL).1
      have hfxr : φ x ≠ r := ((hL_iff (φ x)).mp hfxL).1
      let u := par x
      have huI : u ∈ I := hpar_I x hxr
      have hpar_max : ∀ ℓ : V, ℓ ∈ L → ℓ ≠ r →
          ∀ y ∈ G.neighborFinset ℓ, dep y ≤ dep (par ℓ) := by
        intro ℓ hℓ hℓr y hy
        obtain ⟨-, hya, hne⟩ := hL_nbr_anc hℓ ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
        exact (isAncFn_strict_to_par (hstep ℓ hℓr).2 hya hne).1
      have hp_in_x : par x ∈ G.neighborFinset x :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hstep x hxr).1.symm
      have hp_in_fx : par (φ x) ∈ G.neighborFinset (φ x) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hstep (φ x) hfxr).1.symm
      have hdep_par_eq : dep (par (φ x)) = dep (par x) :=
        le_antisymm
          (hpar_max x hxL hxr (par (φ x)) (hnb_eq ▸ hp_in_fx))
          (hpar_max (φ x) hfxL hfxr (par x) (hnb_eq.symm ▸ hp_in_x))
      have hpar_fx : par (φ x) = u :=
        hL_nbr_dep_inj hxL ((SimpleGraph.mem_neighborFinset _ _ _).mp (hnb_eq ▸ hp_in_fx))
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hp_in_x) hdep_par_eq
      have hx_chL : x ∈ chL u := Finset.mem_filter.mpr ⟨(hmem_ch u x).mpr ⟨hxr, rfl⟩, hxL⟩
      have hfx_chL : φ x ∈ chL u :=
        Finset.mem_filter.mpr ⟨(hmem_ch u (φ x)).mpr ⟨hfxr, hpar_fx⟩, hfxL⟩
      refine hlinj u huI (φ x) hfx_chL x hx_chL hnb_eq fun y hy => ?_
      have hyx : G.Adj x y := (SimpleGraph.mem_neighborFinset _ _ _).mp (hnb_eq ▸ hy)
      have hyI : y ∈ I := (hL_nbr_anc hxL hyx).1
      have hc := hφc s(x, y) hyx
      rw [Sym2.map_mk, hfixI φ hφc y hyI, hmkCol_leaf f hfx_chL hyI,
        hmkCol_leaf f hx_chL hyI] at hc
      exact Fin.castSucc_inj.mp hc
  have hexists_leafInj : ∀ u ∈ I, ∃ g : V → V → Fin m,
      ∀ ℓ₁ ∈ chL u, ∀ ℓ₂ ∈ chL u, G.neighborFinset ℓ₁ = G.neighborFinset ℓ₂ →
        (∀ y ∈ G.neighborFinset ℓ₁, g ℓ₁ y = g ℓ₂ y) → ℓ₁ = ℓ₂ := by
    intro u _
    by_cases hur : u = r
    · subst hur
      exact ⟨fun _ _ => ⟨0, by omega⟩,
        fun ℓ hℓ => by rw [hr_chL] at hℓ; exact absurd hℓ (Finset.notMem_empty _)⟩
    · let A : chL u → Set (Finset (V × Fin m)) := fun ℓ =>
        Set.range (fun α : G.neighborFinset ℓ.1 → Fin m =>
          (G.neighborFinset ℓ.1).attach.image (fun y => (y.1, α y)))
      have hA : ∀ ℓ : chL u, ∃ B : Finset (Finset (V × Fin m)), B.card = M ∧ (B : Set _) ⊆ A ℓ := by
        intro ℓ
        let emb : (G.neighborFinset ℓ.1 → Fin m) → Finset (V × Fin m) := fun α =>
          (G.neighborFinset ℓ.1).attach.image (fun y => (y.1, α y))
        have hinj : Function.Injective emb := by
          intro α₁ α₂ heq
          funext y
          have hm : (y.1, α₁ y) ∈ emb α₂ :=
            heq ▸ Finset.mem_image.mpr ⟨y, Finset.mem_attach _ y, rfl⟩
          obtain ⟨y', -, hy'⟩ := Finset.mem_image.mp hm
          have hyeq : y' = y := Subtype.ext (Prod.mk.inj hy').1
          exact (hyeq ▸ (Prod.mk.inj hy').2).symm
        have hcard_ge : M ≤ (Finset.univ.image emb).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
            Fintype.card_coe, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.pow_le_pow_right (by omega) (hdeg_ge ℓ.1)
        obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcard_ge
        refine ⟨B, hBcard, fun s hs => ?_⟩
        obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp (hBsub hs)
        exact ⟨α, rfl⟩
      have hlt : Fintype.card (chL u) < M := by rw [Fintype.card_coe]; exact hchL_lt u hur
      obtain ⟨pick, hpick_mem, hpick_inj⟩ :=
        exists_transversal_avoiding hA ∅ (by rw [Finset.card_empty]; omega)
      let αOf : ∀ ℓ : chL u, G.neighborFinset ℓ.1 → Fin m :=
        fun ℓ => Classical.choose (hpick_mem ℓ).1
      refine ⟨fun ℓ y =>
        if hℓ : ℓ ∈ chL u then
          if hy : y ∈ G.neighborFinset ℓ then αOf ⟨ℓ, hℓ⟩ ⟨y, hy⟩ else ⟨0, by omega⟩
        else ⟨0, by omega⟩, ?_⟩
      intro ℓ₁ h1 ℓ₂ h2 hnb heq
      have hpeq : pick ⟨ℓ₁, h1⟩ = pick ⟨ℓ₂, h2⟩ := by
        rw [← Classical.choose_spec (hpick_mem ⟨ℓ₁, h1⟩).1,
          ← Classical.choose_spec (hpick_mem ⟨ℓ₂, h2⟩).1]
        ext ⟨y, c⟩
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨y', hy'⟩, rfl, rfl⟩
          have hy2 : y' ∈ G.neighborFinset ℓ₂ := hnb ▸ hy'
          refine ⟨⟨y', hy2⟩, rfl, ?_⟩
          have h := heq y' hy'
          simp only [h1, h2, hy', hy2, ↓reduceDIte] at h
          exact h.symm
        · rintro ⟨⟨y', hy'⟩, rfl, rfl⟩
          have hy1 : y' ∈ G.neighborFinset ℓ₁ := hnb.symm ▸ hy'
          refine ⟨⟨y', hy1⟩, rfl, ?_⟩
          have h := heq y' hy1
          simp only [h1, h2, hy1, hy', ↓reduceDIte] at h
          exact h
      exact congrArg Subtype.val (hpick_inj hpeq)
  let baseF : V → V → V → Fin m := fun u =>
    if hu : u ∈ I then Classical.choose (hexists_leafInj u hu)
    else fun _ _ => ⟨0, by omega⟩
  have hbaseF_inj : ∀ u ∈ I, LeafInj u baseF := by
    intro u hu
    simp only [LeafInj, baseF, hu, ↓reduceDIte]
    exact Classical.choose_spec (hexists_leafInj u hu)
  have hiCode_sub_congr : ∀ {f₁ f₂ : V → V → V → Fin m} (z v : I), v ≠ rI →
      (∀ w ∈ leavesInt, isAnc v.1 w → f₁ w = f₂ w) →
      iCode G T hT_tree (mkCol f₁) z (some (parI v)) v =
        iCode G T hT_tree (mkCol f₂) z (some (parI v)) v := by
    intro f₁ f₂ z v hvr heq
    have hv_ne : v.1 ≠ r := fun h => hvr (Subtype.ext h)
    refine iCode_congr_on G T hT_tree (mkCol f₁) (mkCol f₂) z (Fintype.card I) (parI v) v
      (hT_adj_parI v hvr) ?_
    intro w hreach hdw ℓ hℓN hℓI y hℓy
    have hvw : isAnc v.1 w.1 := hT_walk_desc hvr hreach
    have hwr : w ≠ rI := fun h => by
      have h1 := hvw.1
      have h2 := (hstep v.1 hv_ne).2
      rw [h] at h1; change dep v.1 ≤ dep r at h1; rw [hdep_r] at h1; omega
    have hwL : w.1 ∈ leavesInt := ((hT_deg_one_iff w).mp hdw).resolve_left hwr
    have hℓ_chL : ℓ ∈ chL w.1 := by
      rw [hleafInt_chL_eq hwL]
      exact Finset.mem_filter.mpr ⟨hℓN, (hmem_L ℓ).mpr hℓI⟩
    rw [hmkCol_leaf f₁ hℓ_chL y.2, hmkCol_leaf f₂ hℓ_chL y.2, heq w.1 hwL hvw]
  let GoodAt : I → I → (V → V → V → Fin m) → Prop := fun z v f =>
    (∀ w ∈ leavesInt, isAnc v.1 w → LeafInj w f) ∧
    (∀ (u : I), isAnc v.1 u.1 → ∀ c₁ ∈ chI u.1, ∀ c₂ ∈ chI u.1,
      ∀ (hc₁ : c₁ ∈ I) (hc₂ : c₂ ∈ I),
      iCode G T hT_tree (mkCol f) z (some u) ⟨c₁, hc₁⟩ =
        iCode G T hT_tree (mkCol f) z (some u) ⟨c₂, hc₂⟩ → c₁ = c₂)
  have hGoodAt_congr : ∀ {f₁ f₂ : V → V → V → Fin m} {z v : I}, v ≠ rI →
      (∀ w ∈ leavesInt, isAnc v.1 w → f₁ w = f₂ w) →
      GoodAt z v f₁ → GoodAt z v f₂ := by
    intro f₁ f₂ z v hvr heq ⟨hli, hrig⟩
    refine ⟨fun w hw hvw => ?_, fun u hvu c₁ hc₁m c₂ hc₂m hc₁ hc₂ hcode => ?_⟩
    · intro ℓ₁ h1 ℓ₂ h2 hnb hf
      refine hli w hw hvw ℓ₁ h1 ℓ₂ h2 hnb fun y hy => ?_
      rw [heq w hw hvw]
      exact hf y hy
    · have hpar_eq : ∀ (c : V) (hcm : c ∈ chI u.1) (hcI : c ∈ I),
          parI ⟨c, hcI⟩ = u ∧ (⟨c, hcI⟩ : I) ≠ rI ∧ isAnc v.1 c := by
        intro c hcm hcI
        obtain ⟨hcr, hpc⟩ := (hmem_ch u.1 c).mp (Finset.mem_filter.mp hcm).1
        refine ⟨Subtype.ext (by simp only [parI, hcr, ↓reduceDIte, hpc]),
          fun h => hcr (congrArg Subtype.val h),
          isAncFn_trans hvu (hpc ▸ isAncFn_par (hstep c hcr).2)⟩
      obtain ⟨hp1, hnr1, hvc1⟩ := hpar_eq c₁ hc₁m hc₁
      obtain ⟨hp2, hnr2, hvc2⟩ := hpar_eq c₂ hc₂m hc₂
      have he1 := hiCode_sub_congr (f₁ := f₁) (f₂ := f₂) z ⟨c₁, hc₁⟩ hnr1
        (fun w hw hcw => heq w hw (isAncFn_trans hvc1 hcw))
      have he2 := hiCode_sub_congr (f₁ := f₁) (f₂ := f₂) z ⟨c₂, hc₂⟩ hnr2
        (fun w hw hcw => heq w hw (isAncFn_trans hvc2 hcw))
      rw [hp1] at he1; rw [hp2] at he2
      exact hrig u hvu c₁ hc₁m c₂ hc₂m hc₁ hc₂ ((he1.trans hcode).trans he2.symm)
  have hGoodAt_fix : ∀ {f : V → V → V → Fin m} {z v : I}
      (φ : G ≃g G) (hφc : ∀ e ∈ G.edgeSet, mkCol f (e.map φ) = mkCol f e)
      (ψ : T ≃g T) (hψ : ∀ a : I, (ψ a).1 = φ a.1),
      v ≠ rI → GoodAt z v f → ψ z = z → ψ v = v → ψ (parI v) = parI v →
      ∀ (x : I), isAnc v.1 x.1 → ψ x = x := by
    intro f z v φ hφc ψ hψ hvr hgood hψz hψv hψpv x hvx
    have hind : ∀ (d : ℕ) (x : I), isAnc v.1 x.1 → dep x.1 - dep v.1 ≤ d → ψ x = x := by
      intro d
      induction d with
      | zero =>
        intro x hvx hd
        have heq : v = x := Subtype.ext (isAncFn_of_eq_dep hvx (isAncFn_refl par dep x.1) (by
          have := hvx.1; omega))
        exact heq ▸ hψv
      | succ d ihd =>
        intro x hvx hd
        by_cases hne : v.1 = x.1
        · exact (Subtype.ext hne) ▸ hψv
        · have hxr : x.1 ≠ r := fun h => by
            have hle0 := hvx.1; rw [h, hdep_r] at hle0
            have hvr' : v.1 ≠ r := fun h0 => hvr (Subtype.ext h0)
            have hs0 := (hstep v.1 hvr').2; omega
          let u : I := parI x
          have hu_val : u.1 = par x.1 := by simp only [u, parI, hxr, ↓reduceDIte]
          have hvu : isAnc v.1 u.1 := by
            rw [hu_val]; exact isAncFn_strict_to_par (hstep x.1 hxr).2 hvx hne
          have hψu : ψ u = u := ihd u hvu (by
            have := (hstep x.1 hxr).2; rw [hu_val]; omega)
          have hψpu : ψ (parI u) = parI u := by
            by_cases huv : u = v
            · exact huv ▸ hψpv
            · have hur : u.1 ≠ r := fun h => by
                have hv_ne : v.1 ≠ r := fun h0 => hvr (Subtype.ext h0)
                have h1 := hvu.1
                have h2 := (hstep v.1 hv_ne).2
                rw [h, hdep_r] at h1; omega
              have h1 : (parI u).1 = par u.1 := by simp only [parI, hur, ↓reduceDIte]
              have hvpu : isAnc v.1 (parI u).1 := by
                rw [h1]
                exact isAncFn_strict_to_par (hstep u.1 hur).2 hvu
                  (fun h => huv (Subtype.ext h.symm))
              exact ihd (parI u) hvpu (by
                have h2 : dep (par u.1) + 1 = dep (par x.1) := by
                  rw [← hu_val]; exact (hstep u.1 hur).2
                have h3 : dep (par x.1) + 1 = dep x.1 := (hstep x.1 hxr).2
                change dep (parI u).1 - dep v.1 ≤ d
                rw [h1]; omega)
          have hx_chI : x.1 ∈ chI u.1 :=
            Finset.mem_filter.mpr ⟨(hmem_ch u.1 x.1).mpr ⟨hxr, hu_val.symm⟩, x.2⟩
          have hfx_adj : T.Adj u (ψ x) := by
            rw [← hψu]
            exact ψ.map_rel_iff.mpr (hT_adj_parI x (fun h => hxr (congrArg Subtype.val h)))
          have hfx_chI : (ψ x).1 ∈ chI u.1 := by
            rcases hfx_adj with ⟨hur, hpu⟩ | ⟨hfxr, hpfx⟩
            · have hpeq : parI u = ψ x :=
                Subtype.ext (by simp only [parI, hur, ↓reduceDIte, hpu])
              have hx_eq : x = parI u := ψ.injective (hpeq.symm.trans hψpu.symm)
              have h1 := (hstep u.1 hur).2
              have h2 := (hstep x.1 hxr).2
              have hxv : x.1 = par u.1 := by
                have := congrArg Subtype.val hx_eq
                simp only [parI, hur, ↓reduceDIte] at this
                exact this
              rw [← hu_val] at h2; rw [hxv] at h2; omega
            · exact Finset.mem_filter.mpr ⟨(hmem_ch u.1 (ψ x).1).mpr ⟨hfxr, hpfx⟩, (ψ x).2⟩
          have hcode := iCode_equivariant G T hT_tree (mkCol f) φ hφc ψ hψ z (some u) x
          simp only [Option.map_some, hψz, hψu] at hcode
          exact Subtype.ext (hgood.2 u hvu (ψ x).1 hfx_chI x.1 hx_chI (ψ x).2 x.2 hcode)
    exact hind (dep x.1 - dep v.1) x hvx (le_refl _)
  let : DecidableEq (TCode (m + 1) (Fintype.card I)) := Classical.decEq _
  let codeSet : I → I → Set (TCode (m + 1) (Fintype.card I)) := fun z v =>
    {tc | ∃ f : V → V → V → Fin m, GoodAt z v f ∧
      iCode G T hT_tree (mkCol f) z (some (parI v)) v = tc}
  have habundance : ∀ (z v : I), isAnc z.1 v.1 → z ≠ v →
      ∃ B : Finset (TCode (m + 1) (Fintype.card I)), B.card = M ∧ (B : Set _) ⊆ codeSet z v := by
    intro z v hzv hzne
    have hind : ∀ (h : ℕ) (v : I), Fintype.card V - dep v.1 ≤ h →
        isAnc z.1 v.1 → z ≠ v →
        ∃ B : Finset (TCode (m + 1) (Fintype.card I)),
          B.card = M ∧ (B : Set _) ⊆ codeSet z v := by
      intro h
      induction h with
      | zero =>
        intro v hh hzv hzne
        have hvr : v.1 ≠ r := fun h0 => by
          have := hzv.1; rw [h0, hdep_r] at this
          have hzr : z.1 = r := by
            by_contra hnr; have := (hstep z.1 hnr).2; omega
          exact hzne (Subtype.ext (hzr.trans h0.symm))
        have hdep_lt : dep v.1 < Fintype.card V := by
          obtain ⟨p, hp, hpl, -⟩ := hanc_path rI v (hroot v.1)
          have hsup := hp.support_nodup.length_le_card
          rw [SimpleGraph.Walk.length_support, hpl, hdep_r, Nat.sub_zero] at hsup
          have hle : Fintype.card I ≤ Fintype.card V := by
            rw [Fintype.card_coe]; exact Finset.card_le_univ I
          omega
        omega
      | succ h ihh =>
        intro v hh hzv hzne
        have hv_ne : v.1 ≠ r := fun h0 => by
          have := hzv.1; rw [h0, hdep_r] at this
          have hzr : z.1 = r := by
            by_contra hnr; have := (hstep z.1 hnr).2; omega
          exact hzne (Subtype.ext (hzr.trans h0.symm))
        have hvr : v ≠ rI := fun h0 => hv_ne (congrArg Subtype.val h0)
        by_cases hvl : v.1 ∈ leavesInt
        · let mkRec : ∀ (ℓ : chL v.1),
              ({y : I // G.Adj ℓ.1 y.1} → Fin m) → Finset (Bool × ℕ × Fin (m + 1)) :=
            fun ℓ α =>
              ((Finset.univ : Finset I).filter (fun x : I => G.Adj ℓ.1 x.1)).attach.image
                (fun y : {x : I // x ∈ (Finset.univ : Finset I).filter
                    (fun x : I => G.Adj ℓ.1 x.1)} =>
                  (if y.1 ∈ (tpath hT_tree z v).erase z then true else false,
                    T.dist z y.1, (α ⟨y.1, (Finset.mem_filter.mp y.2).2⟩).castSucc))
          let A : chL v.1 → Set (Finset (Bool × ℕ × Fin (m + 1))) :=
            fun ℓ => Set.range (mkRec ℓ)
          have hA : ∀ ℓ : chL v.1, ∃ B : Finset (Finset (Bool × ℕ × Fin (m + 1))),
              B.card = M ∧ (B : Set _) ⊆ A ℓ := by
            intro ℓ
            have hinj : Function.Injective (mkRec ℓ) := by
              intro α₁ α₂ heq
              funext ⟨y, hy⟩
              have hyf : y ∈ (Finset.univ : Finset I).filter (fun x => G.Adj ℓ.1 x.1) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
              have hm : (if y ∈ (tpath hT_tree z v).erase z then true else false,
                  T.dist z y, (α₁ ⟨y, hy⟩).castSucc) ∈ mkRec ℓ α₂ :=
                heq ▸ Finset.mem_image.mpr ⟨⟨y, hyf⟩, Finset.mem_attach _ _, rfl⟩
              obtain ⟨⟨y', hy'f⟩, -, hy'eq⟩ := Finset.mem_image.mp hm
              have hy' : G.Adj ℓ.1 y'.1 := (Finset.mem_filter.mp hy'f).2
              have h1 := (Prod.mk.inj hy'eq).1
              have h2 := (Prod.mk.inj (Prod.mk.inj hy'eq).2).1
              have h3 := (Prod.mk.inj (Prod.mk.inj hy'eq).2).2
              have hyeq : y' = y := hkey_inj hzv hzne hvl ℓ.1 ℓ.2 y' y hy' hy h1 h2
              subst hyeq
              exact (Fin.castSucc_inj.mp h3).symm
            have hnb_card : Fintype.card {y : I // G.Adj ℓ.1 y.1} = G.degree ℓ.1 := by
              have hℓL : ℓ.1 ∈ L := (Finset.mem_filter.mp ℓ.2).2
              rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe]
              refine Fintype.card_congr
                { toFun := fun y => ⟨y.1.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr y.2⟩
                  invFun := fun y =>
                    let hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp y.2
                    ⟨⟨y.1, (hL_nbr_anc hℓL hadj).1⟩, hadj⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            have hge : M ≤ (Finset.univ.image (mkRec ℓ)).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
                Fintype.card_fin, hnb_card]
              exact Nat.pow_le_pow_right (by omega) (hdeg_ge ℓ.1)
            obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
            refine ⟨B, hBcard, fun s hs => ?_⟩
            obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp (hBsub hs)
            exact ⟨α, rfl⟩
          have hs_pos : 0 < Fintype.card (chL v.1) := by
            rw [Fintype.card_coe]; exact hleafInt_chL_pos hvl
          have hs_lt : Fintype.card (chL v.1) < M := by
            rw [Fintype.card_coe]; exact hchL_lt v.1 hv_ne
          obtain ⟨g, hg_mem, hg_inj, hg_im_inj⟩ :=
            exists_many_transversal_finsets hs_pos hs_lt hA
          let αt : Fin M → ∀ ℓ : chL v.1, {y : I // G.Adj ℓ.1 y.1} → Fin m :=
            fun t ℓ => Classical.choose (hg_mem t ℓ)
          let ftFn : Fin M → V → V → V → Fin m := fun t => Function.update baseF v.1 (fun ℓ y =>
            if hℓ : ℓ ∈ chL v.1 then
              if hy : y ∈ I then
                if ha : G.Adj ℓ y then αt t ⟨ℓ, hℓ⟩ ⟨⟨y, hy⟩, ha⟩ else ⟨0, by omega⟩
              else ⟨0, by omega⟩
            else ⟨0, by omega⟩)
          have hirec_fn : ∀ (t : Fin M) (ℓ : chL v.1),
              irec G hT_tree (mkCol (ftFn t)) z v ℓ.1 = g t ℓ := by
            intro t ℓ
            let ft := ftFn t
            rw [← Classical.choose_spec (hg_mem t ℓ)]
            unfold irec mkRec
            ext x
            simp only [Finset.mem_image, Finset.mem_attach, true_and]
            constructor
            · rintro ⟨y, hy, rfl⟩
              have ha : G.Adj ℓ.1 y.1 := (Finset.mem_filter.mp hy).2
              refine ⟨⟨y, hy⟩, ?_⟩
              have hcol : mkCol ft s(ℓ.1, y.1) = (αt t ℓ ⟨y, ha⟩).castSucc := by
                rw [hmkCol_leaf ft ℓ.2 y.2]
                simp only [ft, ftFn, Function.update_self, ℓ.2, y.2, ha, ↓reduceDIte]
              exact Prod.ext rfl (Prod.ext rfl hcol.symm)
            · rintro ⟨⟨y, hy⟩, rfl⟩
              have ha : G.Adj ℓ.1 y.1 := (Finset.mem_filter.mp hy).2
              refine ⟨y, hy, ?_⟩
              have hcol : mkCol ft s(ℓ.1, y.1) = (αt t ℓ ⟨y, ha⟩).castSucc := by
                rw [hmkCol_leaf ft ℓ.2 y.2]
                simp only [ft, ftFn, Function.update_self, ℓ.2, y.2, ha, ↓reduceDIte]
              exact Prod.ext rfl (Prod.ext rfl hcol)
          have hlift_fn : ∀ t : Fin M,
              tcodeLift (Fintype.card I)
                (iCode G T hT_tree (mkCol (ftFn t)) z (some (parI v)) v) =
                ((Finset.univ.image (g t)).val, 0) := by
            intro t
            rw [iCode_lift_unfold G T hT_tree (mkCol (ftFn t)) z (parI v) v (hT_adj_parI v hvr)]
            have hd1 : T.degree v = 1 := (hT_deg_one_iff v).mpr (Or.inr hvl)
            have hnb_empty : (T.neighborFinset v).filter (fun w => w ≠ parI v) = ∅ := by
              refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
              have hw' := Finset.mem_filter.mp hw
              have hp_mem : parI v ∈ T.neighborFinset v :=
                (T.mem_neighborFinset v (parI v)).mpr (hT_adj_parI v hvr).symm
              have h2 : ({parI v, w} : Finset I).card = 2 := Finset.card_pair hw'.2.symm
              have hsub : ({parI v, w} : Finset I) ⊆ T.neighborFinset v := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxw
                · exact hp_mem
                · exact Finset.mem_singleton.mp hxw ▸ hw'.1
              have hle := Finset.card_le_card hsub
              rw [h2, T.card_neighborFinset_eq_degree, hd1] at hle
              omega
            simp only [hnb_empty, Finset.empty_val, Multiset.map_zero, iLeaf, hd1, ↓reduceIte]
            refine Prod.ext ?_ rfl
            have hchL_eq : (G.neighborFinset v.1).filter (fun ℓ => ℓ ∉ I) = chL v.1 := by
              rw [hleafInt_chL_eq hvl]
              exact Finset.filter_congr fun ℓ _ => (hmem_L ℓ).symm
            rw [hchL_eq, Finset.image_val_of_injOn (fun a _ b _ hab => hg_inj t hab)]
            have h1 : (Finset.univ : Finset (chL v.1)).val.map Subtype.val = (chL v.1).val :=
              Multiset.attach_map_val (chL v.1).val
            rw [← h1, Multiset.map_map]
            exact Multiset.map_congr rfl fun ℓ _ => hirec_fn t ℓ
          let tcOf : Fin M → TCode (m + 1) (Fintype.card I) :=
            fun t => iCode G T hT_tree (mkCol (ftFn t)) z (some (parI v)) v
          have htc_inj : Function.Injective tcOf := fun t₁ t₂ heq => by
            have hl := (hlift_fn t₁).symm.trans
              ((congrArg (tcodeLift (Fintype.card I)) heq).trans (hlift_fn t₂))
            exact hg_im_inj (Finset.val_inj.mp (Prod.mk.inj hl).1)
          refine ⟨Finset.univ.image tcOf, by
            rw [Finset.card_image_of_injective _ htc_inj, Finset.card_univ, Fintype.card_fin],
            fun tc htc => ?_⟩
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp htc
          let ft := ftFn t
          have hirec_eq : ∀ ℓ : chL v.1, irec G hT_tree (mkCol ft) z v ℓ.1 = g t ℓ :=
            hirec_fn t
          have hno_strict : ∀ u : I, isAnc v.1 u.1 → u = v := by
            intro u hvu
            by_contra hne
            have hlt : dep v.1 < dep u.1 := by
              rcases eq_or_lt_of_le hvu.1 with heq | hlt
              · exact absurd
                  (Subtype.ext (isAncFn_of_eq_dep hvu (isAncFn_refl par dep u.1) heq).symm) hne
              · exact hlt
            let c : V := par^[dep u.1 - dep v.1 - 1] u.1
            have hiter : ∀ k : ℕ, k ≤ dep u.1 → dep (par^[k] u.1) = dep u.1 - k := by
              intro k
              induction k with
              | zero => intro _; simp
              | succ k ihk =>
                intro hk
                rw [Function.iterate_succ_apply']
                have hp := ihk (by omega)
                have hnr : par^[k] u.1 ≠ r := fun h0 => by rw [h0, hdep_r] at hp; omega
                have hs := (hstep _ hnr).2; omega
            have hdc : dep c = dep v.1 + 1 := by
              have := hiter (dep u.1 - dep v.1 - 1) (by omega)
              change dep c = _ at this; omega
            have hpc : par c = v.1 := by
              have hsub : dep u.1 - dep v.1 = 1 + (dep u.1 - dep v.1 - 1) := by omega
              have h0 := hvu.2; rw [hsub, Function.iterate_add_apply, Function.iterate_one] at h0
              exact h0
            have hcr : c ≠ r := fun h0 => by rw [h0, hdep_r] at hdc; omega
            have hcu : isAnc c u.1 :=
              ⟨by omega, by
                have hsub : dep u.1 - dep c = dep u.1 - dep v.1 - 1 := by omega
                rw [hsub]⟩
            have hcm : c ∈ chI v.1 :=
              Finset.mem_filter.mpr ⟨(hmem_ch v.1 c).mpr ⟨hcr, hpc⟩, hI_anc_closed u.2 hcu⟩
            rw [(Finset.mem_filter.mp hvl).2.2] at hcm
            exact Finset.notMem_empty c hcm
          refine ⟨ft, ⟨?_, ?_⟩, ?_⟩
          · intro w hw hvw
            have hwv : w = v.1 :=
              congrArg Subtype.val (hno_strict ⟨w, (Finset.mem_filter.mp hw).1⟩ hvw)
            subst hwv
            intro ℓ₁ h1 ℓ₂ h2 hnb hfeq
            have hrec : irec G hT_tree (mkCol ft) z v ℓ₁ = irec G hT_tree (mkCol ft) z v ℓ₂ := by
              unfold irec
              have hflt : (Finset.univ : Finset I).filter (fun y => G.Adj ℓ₁ y.1) =
                  (Finset.univ : Finset I).filter (fun y => G.Adj ℓ₂ y.1) := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  ← SimpleGraph.mem_neighborFinset, hnb]
              rw [hflt]
              refine Finset.image_congr fun y hy => ?_
              have hy2 : y.1 ∈ G.neighborFinset ℓ₂ :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hy).2
              have hy1 : y.1 ∈ G.neighborFinset ℓ₁ := hnb.symm ▸ hy2
              rw [hmkCol_leaf ft h1 y.2, hmkCol_leaf ft h2 y.2, hfeq y.1 hy1]
            rw [hirec_eq ⟨ℓ₁, h1⟩, hirec_eq ⟨ℓ₂, h2⟩] at hrec
            exact congrArg Subtype.val (hg_inj t hrec)
          · intro u hvu c₁ hc₁m
            rw [hno_strict u hvu, (Finset.mem_filter.mp hvl).2.2] at hc₁m
            exact absurd hc₁m (Finset.notMem_empty _)
          · exact rfl
        · have hchI_ne : (chI v.1).Nonempty := by
            refine Finset.nonempty_iff_ne_empty.mpr fun hemp => hvl ?_
            exact Finset.mem_filter.mpr ⟨v.2, hv_ne, hemp⟩
          let toI : chI v.1 → I := fun c => ⟨c.1, (Finset.mem_filter.mp c.2).2⟩
          have hc_props : ∀ c : chI v.1,
              (toI c) ≠ rI ∧ parI (toI c) = v ∧ dep (toI c).1 = dep v.1 + 1 ∧
              isAnc z.1 (toI c).1 ∧ z ≠ toI c := by
            intro c
            obtain ⟨hcr, hpc⟩ := (hmem_ch v.1 c.1).mp (Finset.mem_filter.mp c.2).1
            have hdc : dep c.1 = dep v.1 + 1 := by
              have := (hstep c.1 hcr).2; rw [hpc] at this; omega
            have hvc : isAnc v.1 c.1 := by
              have h0 := isAncFn_par (hstep c.1 hcr).2
              rw [hpc] at h0
              exact h0
            exact ⟨fun h0 => hcr (congrArg Subtype.val h0),
              Subtype.ext (by simp only [parI, toI, hcr, ↓reduceDIte, hpc]),
              hdc, isAncFn_trans hzv hvc,
              fun h0 => by
                have hzle := hzv.1
                have hzc : z.1 = c.1 := congrArg Subtype.val h0
                rw [hzc] at hzle
                omega⟩
          have hdep_v_lt : dep v.1 < Fintype.card V := by
            obtain ⟨p, hp, hpl, -⟩ := hanc_path rI v (hroot v.1)
            have hsup := hp.support_nodup.length_le_card
            rw [SimpleGraph.Walk.length_support, hpl, hdep_r, Nat.sub_zero] at hsup
            have hle : Fintype.card I ≤ Fintype.card V := by
              rw [Fintype.card_coe]; exact Finset.card_le_univ I
            omega
          let A : chI v.1 → Set (TCode (m + 1) (Fintype.card I)) := fun c => codeSet z (toI c)
          have hA : ∀ c : chI v.1,
              ∃ B : Finset (TCode (m + 1) (Fintype.card I)), B.card = M ∧ (B : Set _) ⊆ A c := by
            intro c
            obtain ⟨-, -, hdc, hzc, hzne_c⟩ := hc_props c
            exact ihh (toI c) (by omega) hzc hzne_c
          have hk_pos : 0 < Fintype.card (chI v.1) := by
            rw [Fintype.card_coe]; exact Finset.Nonempty.card_pos hchI_ne
          have hk_lt : Fintype.card (chI v.1) < M := by
            rw [Fintype.card_coe]; exact hchI_lt v.1 hv_ne
          obtain ⟨g, hg_mem, hg_inj, hg_im_inj⟩ :=
            exists_many_transversal_finsets hk_pos hk_lt hA
          let fc : Fin M → chI v.1 → V → V → V → Fin m :=
            fun t c => Classical.choose (hg_mem t c)
          have hfc : ∀ (t : Fin M) (c : chI v.1), GoodAt z (toI c) (fc t c) ∧
              iCode G T hT_tree (mkCol (fc t c)) z (some (parI (toI c))) (toI c) = g t c :=
            fun t c => Classical.choose_spec (hg_mem t c)
          have hch_disj : ∀ (c₁ c₂ : chI v.1) {w : V},
              isAnc c₁.1 w → isAnc c₂.1 w → c₁ = c₂ := by
            intro c₁ c₂ w h1 h2
            have hd1 := (hc_props c₁).2.2.1
            have hd2 := (hc_props c₂).2.2.1
            exact Subtype.ext (isAncFn_of_eq_dep h1 h2 (hd1.trans hd2.symm))
          let ftFn : Fin M → V → V → V → Fin m := fun t w =>
            if hw : ∃ c : chI v.1, w ∈ leavesInt ∧ isAnc c.1 w then
              fc t (Classical.choose hw) w
            else baseF w
          have hft_on : ∀ (t : Fin M) (c : chI v.1),
              ∀ w ∈ leavesInt, isAnc c.1 w → ftFn t w = fc t c w := by
            intro t c w hw hcw
            have hex : ∃ c' : chI v.1, w ∈ leavesInt ∧ isAnc c'.1 w := ⟨c, hw, hcw⟩
            simp only [ftFn, hex, ↓reduceDIte]
            have hspec := Classical.choose_spec hex
            rw [hch_disj (Classical.choose hex) c hspec.2 hcw]
          have hft_code : ∀ (t : Fin M) (c : chI v.1),
              iCode G T hT_tree (mkCol (ftFn t)) z (some v) (toI c) = g t c := by
            intro t c
            obtain ⟨hnr, hpv, -⟩ := hc_props c
            rw [← hpv, hiCode_sub_congr z (toI c) hnr (hft_on t c)]
            exact (hfc t c).2
          have hft_good : ∀ (t : Fin M) (c : chI v.1), GoodAt z (toI c) (ftFn t) := fun t c =>
            hGoodAt_congr (hc_props c).1 (fun w hw hcw => (hft_on t c w hw hcw).symm) (hfc t c).1
          have htoI_inj : Function.Injective toI :=
            fun _ _ hab => Subtype.ext (by simpa [toI] using congrArg Subtype.val hab)
          have hnb_eq : (T.neighborFinset v).filter (fun w => w ≠ parI v) =
              (Finset.univ : Finset (chI v.1)).map ⟨toI, htoI_inj⟩ := by
            ext w
            simp only [Finset.mem_filter, T.mem_neighborFinset, Finset.mem_map,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hadj, hwne⟩
              rcases hadj with ⟨_, hpu⟩ | ⟨hwr, hpw⟩
              · exact absurd (Subtype.ext (by
                  simp only [parI, hv_ne, ↓reduceDIte]; exact hpu.symm)) hwne
              · exact ⟨⟨w.1,
                  Finset.mem_filter.mpr ⟨(hmem_ch v.1 w.1).mpr ⟨hwr, hpw⟩, w.2⟩⟩, rfl⟩
            · rintro ⟨c, rfl⟩
              obtain ⟨hnr, hpv, hdc_eq, -⟩ := hc_props c
              have hadj_vc : T.Adj v (toI c) := by rw [← hpv]; exact hT_adj_parI (toI c) hnr
              refine ⟨hadj_vc, fun hEq => ?_⟩
              have h2 := (hstep v.1 hv_ne).2
              have hcv : c.1 = par v.1 := by
                have := congrArg Subtype.val hEq
                simp only [parI, toI, hv_ne, ↓reduceDIte] at this
                exact this
              change dep c.1 = dep v.1 + 1 at hdc_eq
              rw [hcv] at hdc_eq
              omega
          have hlift_fn : ∀ t : Fin M,
              tcodeLift (Fintype.card I)
                (iCode G T hT_tree (mkCol (ftFn t)) z (some (parI v)) v) =
                (0, (Finset.univ.image (g t)).val) := by
            intro t
            rw [iCode_lift_unfold G T hT_tree (mkCol (ftFn t)) z (parI v) v (hT_adj_parI v hvr)]
            have hd_ne : T.degree v ≠ 1 := fun hd1 =>
              hvl (((hT_deg_one_iff v).mp hd1).resolve_left hvr)
            simp only [iLeaf, hd_ne, ↓reduceIte]
            refine Prod.ext rfl ?_
            rw [hnb_eq, Finset.map_val, Multiset.map_map,
              Finset.image_val_of_injOn (fun a _ b _ hab => hg_inj t hab)]
            exact Multiset.map_congr rfl fun c _ => hft_code t c
          let tcOf : Fin M → TCode (m + 1) (Fintype.card I) :=
            fun t => iCode G T hT_tree (mkCol (ftFn t)) z (some (parI v)) v
          have htc_inj : Function.Injective tcOf := fun t₁ t₂ heq => by
            have hl := (hlift_fn t₁).symm.trans
              ((congrArg (tcodeLift (Fintype.card I)) heq).trans (hlift_fn t₂))
            exact hg_im_inj (Finset.val_inj.mp (Prod.mk.inj hl).2)
          refine ⟨Finset.univ.image tcOf, by
            rw [Finset.card_image_of_injective _ htc_inj, Finset.card_univ, Fintype.card_fin],
            fun tc htc => ?_⟩
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp htc
          have hdesc_split : ∀ {x : V}, x ∈ I → isAnc v.1 x →
              x = v.1 ∨ ∃ c : chI v.1, isAnc c.1 x := by
            intro x hxI hvx
            by_cases hxv : x = v.1
            · exact Or.inl hxv
            · refine Or.inr ?_
              have hlt : dep v.1 < dep x := by
                rcases eq_or_lt_of_le hvx.1 with heq | hlt
                · exact absurd (isAncFn_of_eq_dep hvx (isAncFn_refl par dep x) heq).symm hxv
                · exact hlt
              let c : V := par^[dep x - dep v.1 - 1] x
              have hiter : ∀ k : ℕ, k ≤ dep x → dep (par^[k] x) = dep x - k := by
                intro k
                induction k with
                | zero => intro _; simp
                | succ k ihk =>
                  intro hk
                  rw [Function.iterate_succ_apply']
                  have hp := ihk (by omega)
                  have hnr : par^[k] x ≠ r := fun h0 => by rw [h0, hdep_r] at hp; omega
                  have hs := (hstep _ hnr).2; omega
              have hdc : dep c = dep v.1 + 1 := by
                have := hiter (dep x - dep v.1 - 1) (by omega)
                change dep c = _ at this; omega
              have hpc : par c = v.1 := by
                have hsub : dep x - dep v.1 = 1 + (dep x - dep v.1 - 1) := by omega
                have h0 := hvx.2
                rw [hsub, Function.iterate_add_apply, Function.iterate_one] at h0
                exact h0
              have hcr : c ≠ r := fun h0 => by rw [h0, hdep_r] at hdc; omega
              have hcx : isAnc c x :=
                ⟨by omega, by
                  have hsub : dep x - dep c = dep x - dep v.1 - 1 := by omega
                  rw [hsub]⟩
              exact ⟨⟨c, Finset.mem_filter.mpr ⟨(hmem_ch v.1 c).mpr ⟨hcr, hpc⟩,
                hI_anc_closed hxI hcx⟩⟩, hcx⟩
          refine ⟨ftFn t, ⟨?_, ?_⟩, rfl⟩
          · intro w hw hvw
            rcases hdesc_split (Finset.mem_filter.mp hw).1 hvw with rfl | ⟨c, hcw⟩
            · exact absurd hw hvl
            · exact (hft_good t c).1 w hw hcw
          · intro u hvu c₁ hc₁m c₂ hc₂m hc₁ hc₂ hcode
            rcases hdesc_split u.2 hvu with huv | ⟨c, hcu⟩
            · have huv' : u = v := Subtype.ext huv
              subst huv'
              have h1 := hft_code t ⟨c₁, hc₁m⟩
              have h2 := hft_code t ⟨c₂, hc₂m⟩
              exact congrArg Subtype.val (hg_inj t ((h1.symm.trans hcode).trans h2))
            · exact (hft_good t c).2 u hcu c₁ hc₁m c₂ hc₂m hc₁ hc₂ hcode
    exact hind (Fintype.card V - dep v.1) v (le_refl _) hzv hzne
  have hsplice_sibs : ∀ (f₀ : V → V → V → Fin m) (z p : I) (sibs : Finset I)
      (forb : Finset (TCode (m + 1) (Fintype.card I))),
      (∀ v ∈ sibs, v.1 ∈ chI p.1 ∧ isAnc z.1 v.1 ∧ z ≠ v) →
      forb.card + sibs.card ≤ M →
      ∃ f : V → V → V → Fin m,
        (∀ w : V, (¬∃ v ∈ sibs, w ∈ leavesInt ∧ isAnc v.1 w) → f w = f₀ w) ∧
        (∀ v ∈ sibs, GoodAt z v f ∧ iCode G T hT_tree (mkCol f) z (some p) v ∉ forb) ∧
        (∀ v₁ ∈ sibs, ∀ v₂ ∈ sibs,
          iCode G T hT_tree (mkCol f) z (some p) v₁ =
            iCode G T hT_tree (mkCol f) z (some p) v₂ → v₁ = v₂) := by
    intro f₀ z p sibs forb hsibs hcard
    let A : sibs → Set (TCode (m + 1) (Fintype.card I)) := fun v => codeSet z v.1
    have hA : ∀ v : sibs,
        ∃ B : Finset (TCode (m + 1) (Fintype.card I)), B.card = M ∧ (B : Set _) ⊆ A v :=
      fun v => habundance z v.1 (hsibs v.1 v.2).2.1 (hsibs v.1 v.2).2.2
    have hcard' : forb.card + Fintype.card sibs ≤ M := by
      convert hcard using 2
      exact Fintype.card_coe sibs
    obtain ⟨g, hg_mem, hg_inj⟩ := exists_transversal_avoiding hA forb hcard'
    let fv : sibs → V → V → V → Fin m := fun v => Classical.choose (hg_mem v).1
    have hfv : ∀ v : sibs, GoodAt z v.1 (fv v) ∧
        iCode G T hT_tree (mkCol (fv v)) z (some (parI v.1)) v.1 = g v :=
      fun v => Classical.choose_spec (hg_mem v).1
    have hv_props : ∀ v ∈ sibs, v ≠ rI ∧ parI v = p ∧ dep v.1 = dep p.1 + 1 := by
      intro v hv
      obtain ⟨hvr, hpv⟩ := (hmem_ch p.1 v.1).mp (Finset.mem_filter.mp (hsibs v hv).1).1
      have hdv : dep v.1 = dep p.1 + 1 := by
        have := (hstep v.1 hvr).2; rw [hpv] at this; omega
      exact ⟨fun h0 => hvr (congrArg Subtype.val h0),
        Subtype.ext (by simp only [parI, hvr, ↓reduceDIte, hpv]), hdv⟩
    have hsib_disj : ∀ {v₁ v₂ : I}, v₁ ∈ sibs → v₂ ∈ sibs → ∀ {w : V},
        isAnc v₁.1 w → isAnc v₂.1 w → v₁ = v₂ := by
      intro v₁ v₂ hv₁ hv₂ w h1 h2
      exact Subtype.ext (isAncFn_of_eq_dep h1 h2
        ((hv_props v₁ hv₁).2.2.trans (hv_props v₂ hv₂).2.2.symm))
    let f : V → V → V → Fin m := fun w =>
      if hw : ∃ v ∈ sibs, w ∈ leavesInt ∧ isAnc v.1 w then
        fv ⟨Classical.choose hw, (Classical.choose_spec hw).1⟩ w
      else f₀ w
    have hf_on : ∀ v : sibs, ∀ w ∈ leavesInt, isAnc v.1.1 w → f w = fv v w := by
      intro v w hw hvw
      have hex : ∃ v' ∈ sibs, w ∈ leavesInt ∧ isAnc v'.1 w := ⟨v.1, v.2, hw, hvw⟩
      simp only [f, hex, ↓reduceDIte]
      have hsp := Classical.choose_spec hex
      have heq : (⟨Classical.choose hex, hsp.1⟩ : sibs) = v :=
        Subtype.ext (hsib_disj hsp.1 v.2 hsp.2.2 hvw)
      rw [heq]
    have hf_code : ∀ v : sibs, iCode G T hT_tree (mkCol f) z (some p) v.1 = g v := by
      intro v
      obtain ⟨hnr, hpp, -⟩ := hv_props v.1 v.2
      rw [← hpp, hiCode_sub_congr z v.1 hnr (hf_on v)]
      exact (hfv v).2
    refine ⟨f, fun w hnw => by simp only [f, hnw, ↓reduceDIte], ?_, ?_⟩
    · intro v hv
      refine ⟨hGoodAt_congr (hv_props v hv).1
        (fun w hw hvw => (hf_on ⟨v, hv⟩ w hw hvw).symm) (hfv ⟨v, hv⟩).1, ?_⟩
      rw [hf_code ⟨v, hv⟩]
      exact (hg_mem ⟨v, hv⟩).2
    · intro v₁ hv₁ v₂ hv₂ hcode
      rw [hf_code ⟨v₁, hv₁⟩, hf_code ⟨v₂, hv₂⟩] at hcode
      exact congrArg Subtype.val (hg_inj hcode)
  let L₂ : Finset V := L.filter (fun ℓ =>
    ((Finset.univ : Finset I).filter (fun y => G.Adj ℓ y.1 ∧ T.degree y = 1)).card = 2)
  have hmem_L₂ : ∀ ℓ : V, ℓ ∈ L₂ ↔ ∃ w ∈ leavesInt, ℓ ∈ chL w ∧ G.Adj ℓ r := by
    intro ℓ
    simp only [L₂, Finset.mem_filter]
    constructor
    · rintro ⟨hℓL, hc2⟩
      have hℓr : ℓ ≠ r := ((hL_iff ℓ).mp hℓL).1
      let S := (Finset.univ : Finset I).filter (fun y => G.Adj ℓ y.1 ∧ T.degree y = 1)
      have hsub : S ⊆ {rI, ⟨par ℓ, hpar_I ℓ hℓr⟩} := by
        intro y hy
        obtain ⟨hℓy, hd1⟩ := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases (hT_deg_one_iff y).mp hd1 with rfl | hyl
        · exact Or.inl rfl
        · refine Or.inr (Subtype.ext ?_)
          have hℓc : ℓ ∈ chL y.1 := by
            rw [hleafInt_chL_eq hyl]
            exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hℓy.symm, hℓL⟩
          exact ((hmem_ch y.1 ℓ).mp (Finset.mem_filter.mp hℓc).1).2.symm
      have heqS : S = {rI, ⟨par ℓ, hpar_I ℓ hℓr⟩} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hc2]; exact Finset.card_le_two)
      have hr_in : rI ∈ S := heqS ▸ Finset.mem_insert_self _ _
      have hp_in : ⟨par ℓ, hpar_I ℓ hℓr⟩ ∈ S :=
        heqS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hpr : (⟨par ℓ, hpar_I ℓ hℓr⟩ : I) ≠ rI := fun h => by
        rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at heqS
        have hS1 : S.card = 1 := by rw [heqS, Finset.card_singleton]
        change S.card = 2 at hc2; omega
      have hpl : par ℓ ∈ leavesInt :=
        ((hT_deg_one_iff _).mp (Finset.mem_filter.mp hp_in).2.2).resolve_left hpr
      exact ⟨par ℓ, hpl, Finset.mem_filter.mpr ⟨(hmem_ch _ ℓ).mpr ⟨hℓr, rfl⟩, hℓL⟩,
        (Finset.mem_filter.mp hr_in).2.1⟩
    · rintro ⟨w, hwl, hℓc, hℓr⟩
      have hℓL : ℓ ∈ L := (Finset.mem_filter.mp hℓc).2
      have hwI : w ∈ I := (Finset.mem_filter.mp hwl).1
      have hwr : w ≠ r := (Finset.mem_filter.mp hwl).2.1
      have hpw : par ℓ = w := ((hmem_ch w ℓ).mp (Finset.mem_filter.mp hℓc).1).2
      have hℓw : G.Adj ℓ w := (hpw ▸ (hstep ℓ ((hL_iff ℓ).mp hℓL).1).1).symm
      refine ⟨hℓL, ?_⟩
      have heqS : (Finset.univ : Finset I).filter (fun y => G.Adj ℓ y.1 ∧ T.degree y = 1) =
          {rI, ⟨w, hwI⟩} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hℓy, hd1⟩
          rcases (hT_deg_one_iff y).mp hd1 with rfl | hyl
          · exact Or.inl rfl
          · refine Or.inr (Subtype.ext ?_)
            have hc' : ℓ ∈ chL y.1 := by
              rw [hleafInt_chL_eq hyl]
              exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hℓy.symm, hℓL⟩
            exact ((hmem_ch y.1 ℓ).mp (Finset.mem_filter.mp hc').1).2.symm.trans hpw
        · rintro (rfl | rfl)
          · exact ⟨hℓr, hT_deg_r⟩
          · exact ⟨hℓw, (hT_deg_one_iff ⟨w, hwI⟩).mpr (Or.inr hwl)⟩
      rw [heqS, Finset.card_pair (fun h => hwr (congrArg Subtype.val h).symm)]
  have hL₂_map : ∀ f (φ : G ≃g G) (hφc : ∀ e ∈ G.edgeSet, mkCol f (e.map φ) = mkCol f e)
      (ψ : T ≃g T) (hψ : ∀ a : I, (ψ a).1 = φ a.1) (ℓ : V),
      φ ℓ ∈ L₂ ↔ ℓ ∈ L₂ := by
    intro f φ _ ψ hψ ℓ
    have hmemI : ∀ x : V, φ x ∈ I ↔ x ∈ I := by
      intro x
      refine ⟨fun hfx => ?_, fun hx => by rw [← hψ ⟨x, hx⟩]; exact (ψ ⟨x, hx⟩).2⟩
      have heq : φ (ψ.symm ⟨φ x, hfx⟩).1 = φ x := by
        rw [← hψ, ψ.apply_symm_apply]
      rw [← φ.injective heq]; exact (ψ.symm ⟨φ x, hfx⟩).2
    have hdeg : ∀ y : I, T.degree (ψ y) = T.degree y := by
      intro y
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun v _ => ψ.symm v)
        (fun v hv => by
          rw [SimpleGraph.mem_neighborFinset] at hv ⊢
          have := ψ.symm.map_rel_iff.mpr hv; rw [ψ.symm_apply_apply] at this; exact this)
        (fun _ _ _ _ h => ψ.symm.injective h)
        (fun v hv => ⟨ψ v, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (ψ.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)), ψ.symm_apply_apply v⟩)
    simp only [L₂, Finset.mem_filter, hmem_L, hmemI]
    refine and_congr_right fun _ => ?_
    have hcard_eq : ((Finset.univ : Finset I).filter
        (fun y => G.Adj (φ ℓ) y.1 ∧ T.degree y = 1)).card =
        ((Finset.univ : Finset I).filter (fun y => G.Adj ℓ y.1 ∧ T.degree y = 1)).card := by
      refine Finset.card_bij (fun y _ => ψ.symm y) ?_
        (fun _ _ _ _ h => ψ.symm.injective h) ?_
      · intro y hy
        obtain ⟨hadj, hd1⟩ := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← φ.map_rel_iff, ← hψ, ψ.apply_symm_apply]; exact hadj
        · rw [← hdeg (ψ.symm y), ψ.apply_symm_apply]; exact hd1
      · intro y hy
        obtain ⟨hadj, hd1⟩ := (Finset.mem_filter.mp hy).2
        refine ⟨ψ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ψ.symm_apply_apply y⟩
        · rw [hψ, φ.map_rel_iff]; exact hadj
        · rw [hdeg]; exact hd1
    rw [hcard_eq]
  have hfix_from_r : ∀ f, GoodAt rI r₁I f →
      (∀ (φ : G ≃g G) (hφc : ∀ e ∈ G.edgeSet, mkCol f (e.map φ) = mkCol f e)
        (ψ : T ≃g T), (∀ a : I, (ψ a).1 = φ a.1) → ψ rI = rI) →
      ∀ (φ : G ≃g G), (∀ e ∈ G.edgeSet, mkCol f (e.map φ) = mkCol f e) →
        ∀ u ∈ I, φ u = u := by
    intro f hgood hfixr φ hφc u hu
    obtain ⟨ψ, hψ⟩ := haut_restrict f φ hφc
    have hψr : ψ rI = rI := hfixr φ hφc ψ hψ
    have hpar_r₁ : parI r₁I = rI :=
      Subtype.ext (by simp only [parI, r₁I, hr₁_ne, ↓reduceDIte, hr₁_par]; rfl)
    have hr₁_ne_I : r₁I ≠ rI := fun h => hr₁_ne (congrArg Subtype.val h)
    have hψr₁ : ψ r₁I = r₁I := by
      have hadj : T.Adj rI (ψ r₁I) := by
        rw [← hψr]; exact ψ.map_rel_iff.mpr (hpar_r₁ ▸ hT_adj_parI r₁I hr₁_ne_I)
      rcases hadj with ⟨hrr, -⟩ | ⟨hvr, hpv⟩
      · exact absurd rfl hrr
      · exact Subtype.ext (hr₁_uniq _ hvr hpv)
    by_cases hur : u = r
    · subst hur
      exact (hψ rI).symm.trans (congrArg Subtype.val hψr)
    · have hr₁u : isAnc r₁ u := by
        have hdu : 1 ≤ dep u := by have := (hstep u hur).2; omega
        let c : V := par^[dep u - 1] u
        have hiter : ∀ k : ℕ, k ≤ dep u → dep (par^[k] u) = dep u - k := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ihk =>
            intro hk
            rw [Function.iterate_succ_apply']
            have hp := ihk (by omega)
            have hnr : par^[k] u ≠ r := fun h0 => by rw [h0, hdep_r] at hp; omega
            have hs := (hstep _ hnr).2; omega
        have hdc : dep c = 1 := by
          have := hiter (dep u - 1) (by omega); change dep c = _ at this; omega
        have hcr : c ≠ r := fun h0 => by rw [h0, hdep_r] at hdc; omega
        have hpc : par c = r := by
          have hs := (hstep c hcr).2
          by_contra hnr
          have := (hstep (par c) hnr).2; omega
        have hcr₁ : c = r₁ := hr₁_uniq c hcr hpc
        exact hcr₁ ▸ ⟨by omega, by rw [hdc]⟩
      have hfix := hGoodAt_fix φ hφc ψ hψ hr₁_ne_I hgood hψr hψr₁
        (by rw [hpar_r₁]; exact hψr) ⟨u, hu⟩ hr₁u
      exact (hψ ⟨u, hu⟩).symm.trans (congrArg Subtype.val hfix)
  have hroot_colored : ∃ f : V → V → V → Fin m,
      (∀ u ∈ I, LeafInj u f) ∧ GoodAt rI r₁I f := by
    have hr₁_mem : r₁ ∈ chI r := by rw [hr_chI]; exact Finset.mem_singleton_self r₁
    obtain ⟨f, hf_out, hf_in, -⟩ := hsplice_sibs baseF rI rI {r₁I} ∅
      (fun v hv => by
        rw [Finset.mem_singleton.mp hv]
        exact ⟨hr₁_mem, hroot r₁, fun h => hr₁_ne (congrArg Subtype.val h).symm⟩)
      (by rw [Finset.card_empty, Finset.card_singleton]; omega)
    refine ⟨f, fun u hu => ?_, (hf_in r₁I (Finset.mem_singleton_self _)).1⟩
    by_cases h : ∃ v ∈ ({r₁I} : Finset I), u ∈ leavesInt ∧ isAnc v.1 u
    · obtain ⟨v, hv, hul, hvu⟩ := h
      rw [Finset.mem_singleton.mp hv] at hvu
      exact (hf_in r₁I (Finset.mem_singleton_self _)).1.1 u hul hvu
    · have heq := hf_out u h
      intro ℓ₁ h1 ℓ₂ h2 hnb hf'
      refine hbaseF_inj u hu ℓ₁ h1 ℓ₂ h2 hnb fun y hy => ?_
      rw [← heq]; exact hf' y hy
  have hψr_cases : ∀ f (φ : G ≃g G) (hφc : ∀ e ∈ G.edgeSet, mkCol f (e.map φ) = mkCol f e)
      (ψ : T ≃g T), (∀ a : I, (ψ a).1 = φ a.1) → ψ rI = rI ∨ (ψ rI).1 ∈ leavesInt := by
    intro f φ _ ψ _
    have hdeg1 : T.degree (ψ rI) = 1 := by
      rw [← hT_deg_r, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun v _ => ψ.symm v)
        (fun v hv => by
          rw [SimpleGraph.mem_neighborFinset] at hv ⊢
          have := ψ.symm.map_rel_iff.mpr hv; rw [ψ.symm_apply_apply] at this; exact this)
        (fun _ _ _ _ h => ψ.symm.injective h)
        (fun v hv => ⟨ψ v, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (ψ.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)), ψ.symm_apply_apply v⟩)
    exact (hT_deg_one_iff (ψ rI)).mp hdeg1
  let rLeafNbrs : Finset V := (G.neighborFinset r).filter (fun ℓ => ℓ ∈ L)
  let posLeaves : Finset V :=
    leavesInt.filter (fun w => ((chL w).filter (fun ℓ => G.Adj ℓ r)).Nonempty)
  by_cases hcaseA : rLeafNbrs = ∅
  · obtain ⟨f, hlinj, hgood⟩ := hroot_colored
    refine ⟨mkCol f, (I : Set V), hfinish_aut f hlinj (hfix_from_r f hgood ?_), hblueTrunk f⟩
    intro φ hφc ψ hψ
    rcases hψr_cases f φ hφc ψ hψ with h | hwl
    · exact h
    · exfalso
      obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (hleafInt_chL_pos hwl)
      rw [hleafInt_chL_eq hwl] at hℓ
      obtain ⟨hadj, hℓL⟩ := Finset.mem_filter.mp hℓ
      rw [SimpleGraph.mem_neighborFinset, hψ rI] at hadj
      have hpre_adj : G.Adj r (φ.symm ℓ) := by
        rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact hadj
      have hpre_L : φ.symm ℓ ∈ L := (hmem_L _).mpr fun hI => by
        have : φ (φ.symm ℓ) ∈ I := by rw [← hψ ⟨_, hI⟩]; exact (ψ ⟨_, hI⟩).2
        rw [φ.apply_symm_apply] at this
        exact ((hmem_L ℓ).mp hℓL) this
      have hmem : φ.symm ℓ ∈ rLeafNbrs :=
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hpre_adj, hpre_L⟩
      rw [hcaseA] at hmem
      exact Finset.notMem_empty _ hmem
  · by_cases hcaseB1 : 2 ≤ posLeaves.card
    · obtain ⟨f, hlinj, hgood⟩ := hroot_colored
      refine ⟨mkCol f, (I : Set V), hfinish_aut f hlinj (hfix_from_r f hgood ?_), hblueTrunk f⟩
      intro φ hφc ψ hψ
      rcases hψr_cases f φ hφc ψ hψ with h | hwl
      · exact h
      · exfalso
        obtain ⟨w', hw'p, hw'ne⟩ := Finset.exists_mem_ne (by omega : 1 < posLeaves.card) (ψ rI).1
        obtain ⟨hw'l, ℓ₀, hℓ₀⟩ := Finset.mem_filter.mp hw'p
        obtain ⟨hℓ₀c, hℓ₀r⟩ := Finset.mem_filter.mp hℓ₀
        have hℓ₀_L₂ : ℓ₀ ∈ L₂ := (hmem_L₂ ℓ₀).mpr ⟨w', hw'l, hℓ₀c, hℓ₀r⟩
        let nrL₂ := (G.neighborFinset r).filter (fun ℓ => ℓ ∈ L₂)
        let nwL₂ := (G.neighborFinset (ψ rI).1).filter (fun ℓ => ℓ ∈ L₂)
        have hcard_eq : nrL₂.card = nwL₂.card := by
          refine Finset.card_bij (fun ℓ _ => φ ℓ) ?_
            (fun _ _ _ _ h => φ.injective h) ?_
          · intro ℓ hℓ
            obtain ⟨ha, h2⟩ := Finset.mem_filter.mp hℓ
            refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_,
              (hL₂_map f φ hφc ψ hψ ℓ).mpr h2⟩
            rw [hψ rI, φ.map_rel_iff]; exact (SimpleGraph.mem_neighborFinset _ _ _).mp ha
          · intro ℓ hℓ
            obtain ⟨ha, h2⟩ := Finset.mem_filter.mp hℓ
            refine ⟨φ.symm ℓ, Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, ?_⟩,
              φ.apply_symm_apply ℓ⟩
            · rw [← φ.map_rel_iff, φ.apply_symm_apply, ← hψ rI]
              exact (SimpleGraph.mem_neighborFinset _ _ _).mp ha
            · exact (hL₂_map f φ hφc ψ hψ (φ.symm ℓ)).mp (by rw [φ.apply_symm_apply]; exact h2)
        have hsub : nwL₂ ⊆ nrL₂ := by
          intro ℓ hℓ
          obtain ⟨-, h2⟩ := Finset.mem_filter.mp hℓ
          obtain ⟨_, _, -, hℓr⟩ := (hmem_L₂ ℓ).mp h2
          exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hℓr.symm, h2⟩
        have hℓ₀_in_r : ℓ₀ ∈ nrL₂ :=
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hℓ₀r.symm, hℓ₀_L₂⟩
        have hℓ₀_not_w : ℓ₀ ∉ nwL₂ := by
          intro hm
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hm).1
          have hℓ₀L : ℓ₀ ∈ L := (Finset.mem_filter.mp hℓ₀c).2
          have hcw : ℓ₀ ∈ chL (ψ rI).1 := by
            rw [hleafInt_chL_eq hwl]
            exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hℓ₀L⟩
          have hp1 := ((hmem_ch w' ℓ₀).mp (Finset.mem_filter.mp hℓ₀c).1).2
          have hp2 := ((hmem_ch (ψ rI).1 ℓ₀).mp (Finset.mem_filter.mp hcw).1).2
          exact hw'ne (hp1.symm.trans hp2)
        have hlt : nwL₂.card < nrL₂.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun h => hℓ₀_not_w (h ▸ hℓ₀_in_r)⟩)
        omega
    · by_cases hcaseB2 : posLeaves.card = 1
      · obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hcaseB2
        have hw₀_mem : w₀ ∈ posLeaves := hw₀_eq ▸ Finset.mem_singleton_self w₀
        obtain ⟨hw₀l, hw₀_ne⟩ := Finset.mem_filter.mp hw₀_mem
        have hw₀I : w₀ ∈ I := (Finset.mem_filter.mp hw₀l).1
        have hw₀r : w₀ ≠ r := (Finset.mem_filter.mp hw₀l).2.1
        let w₀I : I := ⟨w₀, hw₀I⟩
        have hL₂_eq : L₂ = (chL w₀).filter (fun ℓ => G.Adj ℓ r) := by
          ext ℓ
          rw [hmem_L₂, Finset.mem_filter]
          constructor
          · rintro ⟨w, hwl, hℓc, hℓr⟩
            have hwp : w ∈ posLeaves :=
              Finset.mem_filter.mpr ⟨hwl, ⟨ℓ, Finset.mem_filter.mpr ⟨hℓc, hℓr⟩⟩⟩
            rw [hw₀_eq, Finset.mem_singleton] at hwp
            exact hwp ▸ ⟨hℓc, hℓr⟩
          · exact fun ⟨hℓc, hℓr⟩ => ⟨w₀, hw₀l, hℓc, hℓr⟩
        let one_m : Fin m := ⟨1, by omega⟩
        let one_c : Fin (m + 1) := one_m.castSucc
        have hexists_gw₀ : ∃ gw : V → V → Fin m,
            (∀ ℓ₁ ∈ chL w₀, ∀ ℓ₂ ∈ chL w₀, G.neighborFinset ℓ₁ = G.neighborFinset ℓ₂ →
              (∀ y ∈ G.neighborFinset ℓ₁, gw ℓ₁ y = gw ℓ₂ y) → ℓ₁ = ℓ₂) ∧
            (L₂.filter (fun ℓ => gw ℓ r = one_m)).card <
              (L₂.filter (fun ℓ => gw ℓ w₀ = one_m)).card := by
          let suppSet : Finset (Finset V) := L₂.image (fun ℓ => G.neighborFinset ℓ)
          let grp : Finset V → Finset V := fun U =>
            (chL w₀).filter (fun ℓ => G.neighborFinset ℓ = U)
          have hgrp_asym : ∀ U ∈ suppSet, ∃ e : grp U → (U → Fin m),
              Function.Injective e ∧
              ∃ (hrU : r ∈ U) (hwU : w₀ ∈ U),
                ((Finset.univ : Finset (grp U)).filter (fun x => e x ⟨r, hrU⟩ = one_m)).card <
                  ((Finset.univ : Finset (grp U)).filter
                    (fun x => e x ⟨w₀, hwU⟩ = one_m)).card := by
            intro U hU
            obtain ⟨ℓ₀, hℓ₀L₂, rfl⟩ := Finset.mem_image.mp hU
            rw [hL₂_eq] at hℓ₀L₂
            obtain ⟨hℓ₀c, hℓ₀r⟩ := Finset.mem_filter.mp hℓ₀L₂
            have hrU : r ∈ G.neighborFinset ℓ₀ := (SimpleGraph.mem_neighborFinset _ _ _).mpr hℓ₀r
            have hpw : par ℓ₀ = w₀ := ((hmem_ch w₀ ℓ₀).mp (Finset.mem_filter.mp hℓ₀c).1).2
            have hℓ₀_nr : ℓ₀ ≠ r := ((hmem_ch w₀ ℓ₀).mp (Finset.mem_filter.mp hℓ₀c).1).1
            have hwU : w₀ ∈ G.neighborFinset ℓ₀ :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (hpw ▸ (hstep ℓ₀ hℓ₀_nr).1).symm
            have hs_pos : 1 ≤ (grp (G.neighborFinset ℓ₀)).card :=
              Finset.card_pos.mpr ⟨ℓ₀, Finset.mem_filter.mpr ⟨hℓ₀c, rfl⟩⟩
            have hs_lt : (grp (G.neighborFinset ℓ₀)).card <
                m ^ Fintype.card (G.neighborFinset ℓ₀) := by
              rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
              exact lt_of_le_of_lt (Finset.card_filter_le _ _)
                (lt_of_lt_of_le (hchL_lt w₀ hw₀r) (Nat.pow_le_pow_right (by omega) (hdeg_ge ℓ₀)))
            obtain ⟨F, hFcard, hFlt⟩ := exists_asymmetric_tuple_finset hm
              ⟨r, hrU⟩ ⟨w₀, hwU⟩ (fun h => hw₀r (congrArg Subtype.val h).symm)
              (grp (G.neighborFinset ℓ₀)).card hs_pos hs_lt
            let eqv : grp (G.neighborFinset ℓ₀) ≃ F :=
              Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hFcard])
            refine ⟨fun x => (eqv x).1, fun x₁ x₂ h => eqv.injective (Subtype.ext h),
              hrU, hwU, ?_⟩
            have hcnt : ∀ a : G.neighborFinset ℓ₀,
                ((Finset.univ : Finset (grp (G.neighborFinset ℓ₀))).filter
                  (fun x => (eqv x).1 a = one_m)).card =
                  (F.filter (fun f => f a = one_m)).card := fun a =>
              Finset.card_bij (fun x _ => (eqv x).1)
                (fun x hx => Finset.mem_filter.mpr ⟨(eqv x).2, (Finset.mem_filter.mp hx).2⟩)
                (fun _ _ _ _ h => eqv.injective (Subtype.ext h))
                (fun f hf => ⟨eqv.symm ⟨f, (Finset.mem_filter.mp hf).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    rw [eqv.apply_symm_apply]; exact (Finset.mem_filter.mp hf).2⟩,
                  by rw [eqv.apply_symm_apply]⟩)
            rw [hcnt ⟨r, hrU⟩, hcnt ⟨w₀, hwU⟩]
            exact hFlt
          let gw₀ : V → V → Fin m := baseF w₀
          let gw : V → V → Fin m := fun ℓ y =>
            if hℓ : ℓ ∈ chL w₀ then
              if hU : G.neighborFinset ℓ ∈ suppSet then
                if hy : y ∈ G.neighborFinset ℓ then
                  Classical.choose (hgrp_asym (G.neighborFinset ℓ) hU)
                    ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, rfl⟩⟩ ⟨y, hy⟩
                else ⟨0, by omega⟩
              else gw₀ ℓ y
            else ⟨0, by omega⟩
          refine ⟨gw, ?_, ?_⟩
          · intro ℓ₁ h1 ℓ₂ h2 hnb heq
            by_cases hU : G.neighborFinset ℓ₁ ∈ suppSet
            · let U := G.neighborFinset ℓ₁
              have hU' : U ∈ suppSet := hU
              have hinj := (Classical.choose_spec (hgrp_asym U hU')).1
              have hfn : Classical.choose (hgrp_asym U hU')
                  ⟨ℓ₁, Finset.mem_filter.mpr ⟨h1, rfl⟩⟩ =
                  Classical.choose (hgrp_asym U hU')
                  ⟨ℓ₂, Finset.mem_filter.mpr ⟨h2, hnb.symm⟩⟩ := by
                funext ⟨y, hy⟩
                have h := heq y hy
                have h2U : G.neighborFinset ℓ₂ ∈ suppSet := hnb ▸ hU'
                have hy2 : y ∈ G.neighborFinset ℓ₂ := hnb ▸ hy
                have hcast : ∀ (U₂ : Finset V) (heqU : U = U₂) (hU₂ : U₂ ∈ suppSet)
                    (hℓ₂ : ℓ₂ ∈ chL w₀) (hnb₂ : G.neighborFinset ℓ₂ = U₂) (hy₂ : y ∈ U₂),
                    Classical.choose (hgrp_asym U₂ hU₂)
                      ⟨ℓ₂, Finset.mem_filter.mpr ⟨hℓ₂, hnb₂⟩⟩ ⟨y, hy₂⟩ =
                    Classical.choose (hgrp_asym U hU')
                      ⟨ℓ₂, Finset.mem_filter.mpr ⟨hℓ₂, hnb₂.trans heqU.symm⟩⟩
                      ⟨y, heqU ▸ hy₂⟩ := by
                  rintro _ rfl _ _ _ _; rfl
                have hy1 : y ∈ G.neighborFinset ℓ₁ := hy
                have h1val : gw ℓ₁ y = Classical.choose (hgrp_asym U hU')
                    ⟨ℓ₁, Finset.mem_filter.mpr ⟨h1, rfl⟩⟩ ⟨y, hy⟩ := by
                  simp only [gw, h1, hU, hy1, ↓reduceDIte]
                have h2val : gw ℓ₂ y = Classical.choose (hgrp_asym (G.neighborFinset ℓ₂) h2U)
                    ⟨ℓ₂, Finset.mem_filter.mpr ⟨h2, rfl⟩⟩ ⟨y, hy2⟩ := by
                  simp only [gw, h2, h2U, hy2, ↓reduceDIte]
                rw [← h1val, h, h2val, hcast (G.neighborFinset ℓ₂) hnb h2U h2 rfl hy2]
              exact congrArg Subtype.val (hinj hfn)
            · refine hbaseF_inj w₀ hw₀I ℓ₁ h1 ℓ₂ h2 hnb fun y hy => ?_
              have h := heq y hy
              have hU2 : G.neighborFinset ℓ₂ ∉ suppSet := hnb ▸ hU
              simp only [gw, h1, h2, hU, hU2, ↓reduceDIte] at h
              exact h
          · have hsupp_ne : suppSet.Nonempty := by
              obtain ⟨ℓ, hℓ⟩ := hw₀_ne
              exact ⟨G.neighborFinset ℓ, Finset.mem_image.mpr ⟨ℓ, hL₂_eq ▸ hℓ, rfl⟩⟩
            have hL₂_grp : ∀ U ∈ suppSet, L₂.filter (fun ℓ => G.neighborFinset ℓ = U) = grp U := by
              intro U hU
              obtain ⟨ℓ₀, hℓ₀L₂, rfl⟩ := Finset.mem_image.mp hU
              rw [hL₂_eq] at hℓ₀L₂ ⊢
              have hrU : r ∈ G.neighborFinset ℓ₀ :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hℓ₀L₂).2
              ext ℓ
              simp only [grp, Finset.mem_filter]
              exact ⟨fun ⟨⟨hc, _⟩, he⟩ => ⟨hc, he⟩,
                fun ⟨hc, he⟩ => ⟨⟨hc, (SimpleGraph.mem_neighborFinset _ _ _).mp (he ▸ hrU)⟩, he⟩⟩
            have hsum_eq : ∀ z : V, (L₂.filter (fun ℓ => gw ℓ z = one_m)).card =
                ∑ U ∈ suppSet, ((grp U).filter (fun ℓ => gw ℓ z = one_m)).card := by
              intro z
              rw [← Finset.card_biUnion (by
                intro U₁ _ U₂ _ hne
                refine Finset.disjoint_left.mpr fun ℓ h1 h2 => hne ?_
                have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
                have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
                exact e1.symm.trans e2)]
              refine congrArg Finset.card (Finset.ext fun ℓ => ?_)
              simp only [Finset.mem_filter, Finset.mem_biUnion]
              constructor
              · rintro ⟨hℓ2, hgz⟩
                have hU : G.neighborFinset ℓ ∈ suppSet := Finset.mem_image_of_mem _ hℓ2
                have hc : ℓ ∈ chL w₀ := (Finset.mem_filter.mp (hL₂_eq ▸ hℓ2)).1
                exact ⟨G.neighborFinset ℓ, hU, Finset.mem_filter.mpr ⟨hc, rfl⟩, hgz⟩
              · rintro ⟨U, hU, hℓg, hgz⟩
                have hℓ2 : ℓ ∈ L₂ := (Finset.mem_filter.mp (hL₂_grp U hU ▸ hℓg)).1
                exact ⟨hℓ2, hgz⟩
            rw [hsum_eq r, hsum_eq w₀]
            refine Finset.sum_lt_sum_of_nonempty hsupp_ne fun U hU => ?_
            obtain ⟨-, hrU, hwU, hltU⟩ := Classical.choose_spec (hgrp_asym U hU)
            have hmatch : ∀ (z : V) (hzU : z ∈ U),
                ((grp U).filter (fun ℓ => gw ℓ z = one_m)).card =
                ((Finset.univ : Finset (grp U)).filter
                  (fun x => Classical.choose (hgrp_asym U hU) x ⟨z, hzU⟩ = one_m)).card := by
              intro z hzU
              refine Finset.card_bij (fun ℓ hℓ => ⟨ℓ, (Finset.mem_filter.mp hℓ).1⟩) ?_
                (fun _ _ _ _ h => congrArg Subtype.val h) ?_
              · intro ℓ hℓ
                obtain ⟨hℓg, hgz⟩ := Finset.mem_filter.mp hℓ
                obtain ⟨hℓc, hnb⟩ := Finset.mem_filter.mp hℓg
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hgen : ∀ (U₁ : Finset V) (hnb₁ : G.neighborFinset ℓ = U₁)
                    (hU₁ : U₁ ∈ suppSet) (hz₁ : z ∈ U₁) (hU₀ : G.neighborFinset ℓ ∈ suppSet)
                    (hz₀ : z ∈ G.neighborFinset ℓ),
                    Classical.choose (hgrp_asym U₁ hU₁)
                      ⟨ℓ, Finset.mem_filter.mpr ⟨hℓc, hnb₁⟩⟩ ⟨z, hz₁⟩ =
                    Classical.choose (hgrp_asym (G.neighborFinset ℓ) hU₀)
                      ⟨ℓ, Finset.mem_filter.mpr ⟨hℓc, rfl⟩⟩ ⟨z, hz₀⟩ := by
                  rintro _ rfl _ _ _ _; rfl
                have hUℓ : G.neighborFinset ℓ ∈ suppSet := hnb.symm ▸ hU
                have hzℓ : z ∈ G.neighborFinset ℓ := hnb.symm ▸ hzU
                have hgw : gw ℓ z = Classical.choose (hgrp_asym (G.neighborFinset ℓ) hUℓ)
                    ⟨ℓ, Finset.mem_filter.mpr ⟨hℓc, rfl⟩⟩ ⟨z, hzℓ⟩ := by
                  simp only [gw, hℓc, hUℓ, hzℓ, ↓reduceDIte]
                exact (hgen U hnb hU hzU hUℓ hzℓ).trans (hgw.symm.trans hgz)
              · intro ⟨ℓ, hℓg⟩ hx
                have hval := (Finset.mem_filter.mp hx).2
                obtain ⟨hℓc, hnb⟩ := Finset.mem_filter.mp hℓg
                refine ⟨ℓ, Finset.mem_filter.mpr ⟨hℓg, ?_⟩, rfl⟩
                have hgen : ∀ (U₁ : Finset V) (hnb₁ : G.neighborFinset ℓ = U₁)
                    (hU₁ : U₁ ∈ suppSet) (hz₁ : z ∈ U₁) (hU₀ : G.neighborFinset ℓ ∈ suppSet)
                    (hz₀ : z ∈ G.neighborFinset ℓ),
                    Classical.choose (hgrp_asym (G.neighborFinset ℓ) hU₀)
                      ⟨ℓ, Finset.mem_filter.mpr ⟨hℓc, rfl⟩⟩ ⟨z, hz₀⟩ =
                    Classical.choose (hgrp_asym U₁ hU₁)
                      ⟨ℓ, Finset.mem_filter.mpr ⟨hℓc, hnb₁⟩⟩ ⟨z, hz₁⟩ := by
                  rintro _ rfl _ _ _ _; rfl
                have hUℓ : G.neighborFinset ℓ ∈ suppSet := hnb.symm ▸ hU
                have hzℓ : z ∈ G.neighborFinset ℓ := hnb.symm ▸ hzU
                have hgw : gw ℓ z = Classical.choose (hgrp_asym (G.neighborFinset ℓ) hUℓ)
                    ⟨ℓ, Finset.mem_filter.mpr ⟨hℓc, rfl⟩⟩ ⟨z, hzℓ⟩ := by
                  simp only [gw, hℓc, hUℓ, hzℓ, ↓reduceDIte]
                exact hgw.trans ((hgen U hnb hU hzU hUℓ hzℓ).trans hval)
            rw [hmatch r hrU, hmatch w₀ hwU]
            exact hltU
        obtain ⟨gw₀, hgw₀_inj, hgw₀_lt⟩ := hexists_gw₀
        let f_init : V → V → V → Fin m := Function.update baseF w₀ gw₀
        have hwalk_up : ∀ (k : ℕ) (p : I), isAnc p.1 w₀ → dep p.1 = k →
            ∃ f : V → V → V → Fin m,
              f w₀ = gw₀ ∧
              (∀ u ∈ I, LeafInj u f) ∧
              (p ≠ rI → GoodAt rI p f) := by
          intro k
          have hbound : ∀ (t : ℕ) (p : I), isAnc p.1 w₀ → dep w₀ - dep p.1 = t →
              ∃ f : V → V → V → Fin m,
                f w₀ = gw₀ ∧
                (∀ u ∈ I, LeafInj u f) ∧
                (p ≠ rI → GoodAt rI p f) := by
            intro t
            induction t with
            | zero =>
              intro p hpw hd
              have hpeq : p = w₀I := Subtype.ext
                (isAncFn_of_eq_dep hpw (isAncFn_refl par dep w₀)
                  (Nat.le_antisymm hpw.1 (Nat.le_of_sub_eq_zero hd)))
              subst hpeq
              have hno_strict : ∀ u : I, isAnc w₀ u.1 → u = w₀I := by
                intro u hwu
                by_contra hne
                have hlt : dep w₀ < dep u.1 := by
                  rcases eq_or_lt_of_le hwu.1 with heq | hlt
                  · exact absurd
                      (Subtype.ext (isAncFn_of_eq_dep hwu (isAncFn_refl _ _ _) heq).symm) hne
                  · exact hlt
                let c : V := par^[dep u.1 - dep w₀ - 1] u.1
                have hiter : ∀ j : ℕ, j ≤ dep u.1 → dep (par^[j] u.1) = dep u.1 - j := by
                  intro j
                  induction j with
                  | zero => intro _; simp
                  | succ j ihj =>
                    intro hj; rw [Function.iterate_succ_apply']
                    have hp := ihj (by omega)
                    have hnr : par^[j] u.1 ≠ r := fun h0 => by rw [h0, hdep_r] at hp; omega
                    have hs := (hstep _ hnr).2; omega
                have hdc : dep c = dep w₀ + 1 := by
                  have := hiter (dep u.1 - dep w₀ - 1) (by omega); change dep c = _ at this; omega
                have hpc : par c = w₀ := by
                  have hsub : dep u.1 - dep w₀ = 1 + (dep u.1 - dep w₀ - 1) := by omega
                  have h0 := hwu.2
                  rw [hsub, Function.iterate_add_apply, Function.iterate_one] at h0
                  exact h0
                have hcr : c ≠ r := fun h0 => by rw [h0, hdep_r] at hdc; omega
                have hcu : isAnc c u.1 := ⟨by omega, by
                  show par^[dep u.1 - dep c] u.1 = c
                  have hsub : dep u.1 - dep c = dep u.1 - dep w₀ - 1 := by omega
                  rw [hsub]⟩
                have hcm : c ∈ chI w₀ :=
                  Finset.mem_filter.mpr ⟨(hmem_ch w₀ c).mpr ⟨hcr, hpc⟩, hI_anc_closed u.2 hcu⟩
                rw [(Finset.mem_filter.mp hw₀l).2.2] at hcm
                exact Finset.notMem_empty c hcm
              refine ⟨f_init, Function.update_self w₀ gw₀ baseF, fun u hu => ?_, fun _ => ⟨?_, ?_⟩⟩
              · by_cases huw : u = w₀
                · subst huw; simp only [LeafInj, f_init, Function.update_self]; exact hgw₀_inj
                · simp only [LeafInj, f_init, Function.update_of_ne huw]; exact hbaseF_inj u hu
              · intro w hwl hww
                have heq := congrArg Subtype.val (hno_strict ⟨w, (Finset.mem_filter.mp hwl).1⟩ hww)
                subst heq; simp only [LeafInj, f_init, Function.update_self]; exact hgw₀_inj
              · intro u hwu c₁ hc₁m
                rw [hno_strict u hwu, (Finset.mem_filter.mp hw₀l).2.2] at hc₁m
                exact absurd hc₁m (Finset.notMem_empty _)
            | succ t iht =>
              intro p hpw hd
              have hpne : p.1 ≠ w₀ := fun h => by rw [h] at hd; omega
              have hlt : dep p.1 < dep w₀ := by have := hpw.1; omega
              let nxtV : V := par^[dep w₀ - dep p.1 - 1] w₀
              have hiter : ∀ j : ℕ, j ≤ dep w₀ → dep (par^[j] w₀) = dep w₀ - j := by
                intro j
                induction j with
                | zero => intro _; simp
                | succ j ihj =>
                  intro hj; rw [Function.iterate_succ_apply']
                  have hp := ihj (by omega)
                  have hnr : par^[j] w₀ ≠ r := fun h0 => by rw [h0, hdep_r] at hp; omega
                  have hs := (hstep _ hnr).2; omega
              have hdnxt : dep nxtV = dep p.1 + 1 := by
                have := hiter (dep w₀ - dep p.1 - 1) (by omega); change dep nxtV = _ at this; omega
              have hpnxt : par nxtV = p.1 := by
                have hsub : dep w₀ - dep p.1 = 1 + (dep w₀ - dep p.1 - 1) := by omega
                have h0 := hpw.2; rw [hsub, Function.iterate_add_apply, Function.iterate_one] at h0
                exact h0
              have hnxtr : nxtV ≠ r := fun h0 => by rw [h0, hdep_r] at hdnxt; omega
              have hnxtw : isAnc nxtV w₀ := ⟨by omega, by
                show par^[dep w₀ - dep nxtV] w₀ = nxtV
                have hsub : dep w₀ - dep nxtV = dep w₀ - dep p.1 - 1 := by omega
                rw [hsub]⟩
              have hnxtI : nxtV ∈ I := hI_anc_closed hw₀I hnxtw
              let nxt : I := ⟨nxtV, hnxtI⟩
              have hnxt_ne_r : nxt ≠ rI := fun h0 => hnxtr (congrArg Subtype.val h0)
              have hpar_nxt : parI nxt = p :=
                Subtype.ext (by simp only [parI, nxt, hnxtr, ↓reduceDIte, hpnxt])
              have hnxt_chI : nxtV ∈ chI p.1 :=
                Finset.mem_filter.mpr ⟨(hmem_ch p.1 nxtV).mpr ⟨hnxtr, hpnxt⟩, hnxtI⟩
              obtain ⟨f₀, hf₀w, hf₀inj, hf₀good_imp⟩ :=
                iht nxt hnxtw (by change dep w₀ - dep nxtV = t; omega)
              have hf₀good : GoodAt rI nxt f₀ := hf₀good_imp hnxt_ne_r
              by_cases hpr : p = rI
              · subst hpr
                have hnxt_r₁ : nxt = r₁I := Subtype.ext (hr₁_uniq nxtV hnxtr hpnxt)
                exact ⟨f₀, hf₀w, hf₀inj, fun h => absurd rfl h⟩
              · have hp_ne_r : p.1 ≠ r := fun h0 => hpr (Subtype.ext h0)
                let sibs : Finset I := ((chI p.1).erase nxtV).attach.map
                  ⟨fun c => ⟨c.1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase c.2)).2⟩,
                    fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
                have hsibs_prop : ∀ v ∈ sibs, v.1 ∈ chI p.1 ∧ isAnc r v.1 ∧ rI ≠ v := by
                  intro v hv
                  obtain ⟨⟨c, hc⟩, -, rfl⟩ := Finset.mem_map.mp hv
                  have hcm : c ∈ chI p.1 := Finset.mem_of_mem_erase hc
                  have hcr : c ≠ r := ((hmem_ch p.1 c).mp (Finset.mem_filter.mp hcm).1).1
                  exact ⟨hcm, hroot c, fun h0 => hcr (congrArg Subtype.val h0).symm⟩
                have hsibs_card : sibs.card + 1 ≤ M := by
                  rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem hnxt_chI]
                  have hltc := hchI_lt p.1 hp_ne_r
                  have hpos : 1 ≤ (chI p.1).card := Finset.card_pos.mpr ⟨nxtV, hnxt_chI⟩
                  omega
                let fc := iCode G T hT_tree (mkCol f₀) rI (some p) nxt
                obtain ⟨f, hf_out, hf_in, hf_inj⟩ :=
                  hsplice_sibs f₀ rI p sibs {fc} hsibs_prop (by
                    rw [Finset.card_singleton]; omega)
                have hdisj_nxt : ∀ w ∈ leavesInt, isAnc nxtV w →
                    ¬∃ v ∈ sibs, w ∈ leavesInt ∧ isAnc v.1 w := by
                  intro w _ hnw ⟨v, hvs, _, hvw⟩
                  obtain ⟨⟨c, hc⟩, -, rfl⟩ := Finset.mem_map.mp hvs
                  have hne_cn : c ≠ nxtV := Finset.ne_of_mem_erase hc
                  obtain ⟨hcr, hpc⟩ :=
                    (hmem_ch p.1 c).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).1
                  have hdc : dep c = dep p.1 + 1 := by
                    have := (hstep c hcr).2; rw [hpc] at this; omega
                  exact hne_cn (isAncFn_of_eq_dep hvw hnw (hdc.trans hdnxt.symm))
                have hfnxt_eq : ∀ w ∈ leavesInt, isAnc nxtV w → f w = f₀ w :=
                  fun w hw hnw => hf_out w (hdisj_nxt w hw hnw)
                have hfnxt_good : GoodAt rI nxt f :=
                  hGoodAt_congr hnxt_ne_r (fun w hw hnw => (hfnxt_eq w hw hnw).symm) hf₀good
                have hfnxt_code : iCode G T hT_tree (mkCol f) rI (some p) nxt = fc := by
                  change _ = iCode G T hT_tree (mkCol f₀) rI (some p) nxt
                  rw [← hpar_nxt]
                  exact hiCode_sub_congr rI nxt hnxt_ne_r hfnxt_eq
                have hfw₀ : f w₀ = gw₀ := (hfnxt_eq w₀ hw₀l hnxtw).trans hf₀w
                have hlinj : ∀ u ∈ I, LeafInj u f := by
                  intro u hu
                  by_cases hex : ∃ v ∈ sibs, u ∈ leavesInt ∧ isAnc v.1 u
                  · obtain ⟨v, hvs, hul, hvu⟩ := hex
                    exact (hf_in v hvs).1.1 u hul hvu
                  · have heq := hf_out u hex
                    intro ℓ₁ h1 ℓ₂ h2 hnb hfeq
                    refine hf₀inj u hu ℓ₁ h1 ℓ₂ h2 hnb fun y hy => ?_
                    rw [← heq]; exact hfeq y hy
                have hdesc : ∀ {x : V}, x ∈ I → isAnc p.1 x →
                    x = p.1 ∨ isAnc nxtV x ∨ ∃ v ∈ sibs, isAnc v.1 x := by
                  intro x hxI hpx
                  by_cases hxp : x = p.1
                  · exact Or.inl hxp
                  · have hltx : dep p.1 < dep x := by
                      rcases eq_or_lt_of_le hpx.1 with heq | hlt'
                      · exact absurd (isAncFn_of_eq_dep hpx (isAncFn_refl _ _ _) heq).symm hxp
                      · exact hlt'
                    let c : V := par^[dep x - dep p.1 - 1] x
                    have hitx : ∀ j : ℕ, j ≤ dep x → dep (par^[j] x) = dep x - j := by
                      intro j
                      induction j with
                      | zero => intro _; simp
                      | succ j ihj =>
                        intro hj; rw [Function.iterate_succ_apply']
                        have hp' := ihj (by omega)
                        have hnr : par^[j] x ≠ r := fun h0 => by rw [h0, hdep_r] at hp'; omega
                        have hs := (hstep _ hnr).2; omega
                    have hdc : dep c = dep p.1 + 1 := by
                      have := hitx (dep x - dep p.1 - 1) (by omega); change dep c = _ at this; omega
                    have hpc : par c = p.1 := by
                      have hsub : dep x - dep p.1 = 1 + (dep x - dep p.1 - 1) := by omega
                      have h0 := hpx.2
                      rw [hsub, Function.iterate_add_apply, Function.iterate_one] at h0
                      exact h0
                    have hcr : c ≠ r := fun h0 => by rw [h0, hdep_r] at hdc; omega
                    have hcx : isAnc c x := ⟨by omega, by
                      show par^[dep x - dep c] x = c
                      have hsub : dep x - dep c = dep x - dep p.1 - 1 := by omega
                      rw [hsub]⟩
                    have hcI : c ∈ I := hI_anc_closed hxI hcx
                    by_cases hcn : c = nxtV
                    · exact Or.inr (Or.inl (hcn ▸ hcx))
                    · have hce : c ∈ (chI p.1).erase nxtV := Finset.mem_erase.mpr
                        ⟨hcn, Finset.mem_filter.mpr ⟨(hmem_ch p.1 c).mpr ⟨hcr, hpc⟩, hcI⟩⟩
                      exact Or.inr (Or.inr ⟨⟨c, hcI⟩,
                        Finset.mem_map.mpr ⟨⟨c, hce⟩, Finset.mem_attach _ _, rfl⟩, hcx⟩)
                refine ⟨f, hfw₀, hlinj,
                  fun _ => ⟨fun w hwl _ => hlinj w (Finset.mem_filter.mp hwl).1, ?_⟩⟩
                intro u hpu c₁ hc₁m c₂ hc₂m hc₁ hc₂ hcode
                rcases hdesc u.2 hpu with hup | hnu | ⟨v, hvs, hvu⟩
                · have hup' : u = p := Subtype.ext hup
                  subst hup'
                  have hmem_s : ∀ (c : V) (hcm : c ∈ chI u.1) (hcI : c ∈ I),
                      c ≠ nxtV → (⟨c, hcI⟩ : I) ∈ sibs := fun c hcm _ hcn =>
                    Finset.mem_map.mpr ⟨⟨c, Finset.mem_erase.mpr ⟨hcn, hcm⟩⟩,
                      Finset.mem_attach _ _, rfl⟩
                  by_cases h1 : c₁ = nxtV <;> by_cases h2 : c₂ = nxtV
                  · exact h1.trans h2.symm
                  · have hcn : (⟨c₁, hc₁⟩ : I) = nxt := Subtype.ext h1
                    rw [hcn, hfnxt_code] at hcode
                    exact absurd (Finset.mem_singleton.mpr hcode.symm)
                      (hf_in ⟨c₂, hc₂⟩ (hmem_s c₂ hc₂m hc₂ h2)).2
                  · have hcn : (⟨c₂, hc₂⟩ : I) = nxt := Subtype.ext h2
                    rw [hcn, hfnxt_code] at hcode
                    exact absurd (Finset.mem_singleton.mpr hcode)
                      (hf_in ⟨c₁, hc₁⟩ (hmem_s c₁ hc₁m hc₁ h1)).2
                  · exact congrArg Subtype.val (hf_inj ⟨c₁, hc₁⟩ (hmem_s c₁ hc₁m hc₁ h1)
                      ⟨c₂, hc₂⟩ (hmem_s c₂ hc₂m hc₂ h2) hcode)
                · exact hfnxt_good.2 u hnu c₁ hc₁m c₂ hc₂m hc₁ hc₂ hcode
                · exact (hf_in v hvs).1.2 u hvu c₁ hc₁m c₂ hc₂m hc₁ hc₂ hcode
          exact fun p hpw hdk => hbound (dep w₀ - k) p hpw (by rw [hdk])
        have hr₁w₀ : isAnc r₁ w₀ := by
          have hdw : 1 ≤ dep w₀ := by have := (hstep w₀ hw₀r).2; omega
          let c : V := par^[dep w₀ - 1] w₀
          have hit : ∀ j : ℕ, j ≤ dep w₀ → dep (par^[j] w₀) = dep w₀ - j := by
            intro j
            induction j with
            | zero => intro _; simp
            | succ j ihj =>
              intro hj; rw [Function.iterate_succ_apply']
              have hp := ihj (by omega)
              have hnr : par^[j] w₀ ≠ r := fun h0 => by rw [h0, hdep_r] at hp; omega
              have hs := (hstep _ hnr).2; omega
          have hdc : dep c = 1 := by
            have := hit (dep w₀ - 1) (by omega); change dep c = _ at this; omega
          have hcr : c ≠ r := fun h0 => by rw [h0, hdep_r] at hdc; omega
          have hpc : par c = r := by
            have hs := (hstep c hcr).2
            by_contra hnr; have := (hstep (par c) hnr).2; omega
          exact (hr₁_uniq c hcr hpc) ▸ ⟨by omega, by rw [hdc]⟩
        obtain ⟨f, hfw₀, hlinj, hgood_imp⟩ := hwalk_up (dep r₁) r₁I hr₁w₀ rfl
        have hgood : GoodAt rI r₁I f := hgood_imp (fun h => hr₁_ne (congrArg Subtype.val h))
        refine ⟨mkCol f, (I : Set V), hfinish_aut f hlinj (hfix_from_r f hgood ?_), hblueTrunk f⟩
        intro φ hφc ψ hψ
        rcases hψr_cases f φ hφc ψ hψ with h | hwl
        · exact h
        · exfalso
          by_cases hww₀ : (ψ rI).1 = w₀
          · have hbij : (L₂.filter (fun ℓ => mkCol f s(ℓ, r) = one_c)).card =
                (L₂.filter (fun ℓ => mkCol f s(ℓ, w₀) = one_c)).card := by
              refine Finset.card_bij (fun ℓ _ => φ ℓ) ?_
                (fun _ _ _ _ h => φ.injective h) ?_
              · intro ℓ hℓ
                obtain ⟨hℓ2, hcol⟩ := Finset.mem_filter.mp hℓ
                have hℓr : G.Adj ℓ r := by
                  rw [hL₂_eq] at hℓ2; exact (Finset.mem_filter.mp hℓ2).2
                refine Finset.mem_filter.mpr ⟨(hL₂_map f φ hφc ψ hψ ℓ).mpr hℓ2, ?_⟩
                rw [← hww₀, hψ rI]
                have hc := hφc s(ℓ, r) hℓr
                rw [Sym2.map_mk] at hc
                exact hc.trans hcol
              · intro ℓ hℓ
                obtain ⟨hℓ2, hcol⟩ := Finset.mem_filter.mp hℓ
                have hpre2 : φ.symm ℓ ∈ L₂ :=
                  (hL₂_map f φ hφc ψ hψ (φ.symm ℓ)).mp (by rw [φ.apply_symm_apply]; exact hℓ2)
                have hprer : G.Adj (φ.symm ℓ) r := by
                  rw [hL₂_eq] at hpre2; exact (Finset.mem_filter.mp hpre2).2
                refine ⟨φ.symm ℓ, Finset.mem_filter.mpr ⟨hpre2, ?_⟩, φ.apply_symm_apply ℓ⟩
                have hc := hφc s(φ.symm ℓ, r) hprer
                rw [Sym2.map_mk, φ.apply_symm_apply, ← hψ rI, hww₀] at hc
                exact hc.symm.trans hcol
            have hconv : ∀ (z : V) (hzI : z ∈ I),
                L₂.filter (fun ℓ => mkCol f s(ℓ, z) = one_c) =
                  L₂.filter (fun ℓ => gw₀ ℓ z = one_m) := by
              intro z hzI
              refine Finset.filter_congr fun ℓ hℓ2 => ?_
              have hℓc : ℓ ∈ chL w₀ := (Finset.mem_filter.mp (hL₂_eq ▸ hℓ2)).1
              rw [hmkCol_leaf f hℓc hzI, hfw₀]
              exact Fin.castSucc_inj
            rw [hconv r hr_I, hconv w₀ hw₀I] at hbij
            omega
          · obtain ⟨ℓ₀, hℓ₀⟩ := hw₀_ne
            have hℓ₀2 : ℓ₀ ∈ L₂ := hL₂_eq ▸ hℓ₀
            have hφ2 : φ ℓ₀ ∈ L₂ := (hL₂_map f φ hφc ψ hψ ℓ₀).mpr hℓ₀2
            have hadj_w : G.Adj (φ ℓ₀) (ψ rI).1 := by
              rw [hψ rI, φ.map_rel_iff]; exact (Finset.mem_filter.mp hℓ₀).2
            have hℓφL : φ ℓ₀ ∈ L := (Finset.mem_filter.mp (Finset.mem_filter.mp (hL₂_eq ▸ hφ2)).1).2
            have hcw : φ ℓ₀ ∈ chL (ψ rI).1 := by
              rw [hleafInt_chL_eq hwl]
              exact Finset.mem_filter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_w.symm, hℓφL⟩
            have hcw₀ : φ ℓ₀ ∈ chL w₀ := (Finset.mem_filter.mp (hL₂_eq ▸ hφ2)).1
            have hp1 := ((hmem_ch (ψ rI).1 (φ ℓ₀)).mp (Finset.mem_filter.mp hcw).1).2
            have hp2 := ((hmem_ch w₀ (φ ℓ₀)).mp (Finset.mem_filter.mp hcw₀).1).2
            exact hww₀ (hp1.symm.trans hp2)
      · have hpos_empty : posLeaves = ∅ := Finset.card_eq_zero.mp (by omega)
        have hL₂_empty : L₂ = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun ℓ hℓ => ?_
          obtain ⟨w, hwl, hℓc, hℓr⟩ := (hmem_L₂ ℓ).mp hℓ
          have hwp : w ∈ posLeaves :=
            Finset.mem_filter.mpr ⟨hwl, ⟨ℓ, Finset.mem_filter.mpr ⟨hℓc, hℓr⟩⟩⟩
          rw [hpos_empty] at hwp
          exact Finset.notMem_empty w hwp
        have hr_leaf_nonleaf : ∀ ℓ ∈ G.neighborFinset r, ℓ ∉ I → par ℓ ∉ leavesInt := by
          intro ℓ hℓN hℓI hpl
          have hℓL : ℓ ∈ L := (hmem_L ℓ).mpr hℓI
          have hℓr : ℓ ≠ r := ((hL_iff ℓ).mp hℓL).1
          have hℓc : ℓ ∈ chL (par ℓ) :=
            Finset.mem_filter.mpr ⟨(hmem_ch _ ℓ).mpr ⟨hℓr, rfl⟩, hℓL⟩
          have hℓ2 : ℓ ∈ L₂ := (hmem_L₂ ℓ).mpr
            ⟨par ℓ, hpl, hℓc, ((SimpleGraph.mem_neighborFinset _ _ _).mp hℓN).symm⟩
          rw [hL₂_empty] at hℓ2
          exact Finset.notMem_empty ℓ hℓ2
        have hcardI_ge3 : 3 ≤ Fintype.card I := by
          obtain ⟨ℓ₀, hℓ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hcaseA
          obtain ⟨hℓ₀N, hℓ₀L⟩ := Finset.mem_filter.mp hℓ₀
          have hℓ₀r : ℓ₀ ≠ r := ((hL_iff ℓ₀).mp hℓ₀L).1
          let u₀ : V := par ℓ₀
          have hu₀I : u₀ ∈ I := hpar_I ℓ₀ hℓ₀r
          have hu₀r : u₀ ≠ r := fun h => by
            have : ℓ₀ ∈ chL r := Finset.mem_filter.mpr ⟨(hmem_ch r ℓ₀).mpr ⟨hℓ₀r, h⟩, hℓ₀L⟩
            rw [hr_chL] at this
            exact Finset.notMem_empty ℓ₀ this
          have hu₀_nl : u₀ ∉ leavesInt := hr_leaf_nonleaf ℓ₀ hℓ₀N ((hmem_L ℓ₀).mp hℓ₀L)
          have hchI_u₀ : (chI u₀).Nonempty := by
            refine Finset.nonempty_iff_ne_empty.mpr fun hemp => hu₀_nl ?_
            exact Finset.mem_filter.mpr ⟨hu₀I, hu₀r, hemp⟩
          obtain ⟨v₀, hv₀⟩ := hchI_u₀
          obtain ⟨hv₀r, hpv₀⟩ := (hmem_ch u₀ v₀).mp (Finset.mem_filter.mp hv₀).1
          have hv₀I : v₀ ∈ I := (Finset.mem_filter.mp hv₀).2
          have hdu₀ : 1 ≤ dep u₀ := by have := (hstep u₀ hu₀r).2; omega
          have hdv₀ : dep v₀ = dep u₀ + 1 := by
            have := (hstep v₀ hv₀r).2; rw [hpv₀] at this; omega
          have huv : u₀ ≠ v₀ := fun h => by rw [h] at hdv₀; omega
          have h3 : ({rI, ⟨u₀, hu₀I⟩, ⟨v₀, hv₀I⟩} : Finset I).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton]
              exact fun h => huv (congrArg Subtype.val h)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hu₀r (congrArg Subtype.val h).symm,
                fun h => hv₀r (congrArg Subtype.val h).symm⟩
          exact h3 ▸ Finset.card_le_univ _
        have hiCode_up_congr : ∀ {f₁ f₂ : V → V → V → Fin m} (a : I), a ≠ rI →
            (∀ w : V, w ∉ leavesInt → f₁ w = f₂ w) →
            (∀ w ∈ leavesInt, ¬isAnc a.1 w → f₁ w = f₂ w) →
            iCode G T hT_tree (mkCol f₁) a (some a) (parI a) =
              iCode G T hT_tree (mkCol f₂) a (some a) (parI a) := by
          intro f₁ f₂ a har hnonleaf hnotanc
          refine iCode_congr_on G T hT_tree (mkCol f₁) (mkCol f₂) a (Fintype.card I)
            a (parI a) (hT_adj_parI a har).symm ?_
          intro w hreach hdw ℓ hℓN hℓI y _
          rcases (hT_deg_one_iff w).mp hdw with rfl | hwl
          · have hℓL : ℓ ∈ L := (hmem_L ℓ).mpr hℓI
            have hℓr : ℓ ≠ r := ((hL_iff ℓ).mp hℓL).1
            have hℓc : ℓ ∈ chL (par ℓ) :=
              Finset.mem_filter.mpr ⟨(hmem_ch _ ℓ).mpr ⟨hℓr, rfl⟩, hℓL⟩
            have hnl := hr_leaf_nonleaf ℓ hℓN hℓI
            rw [hmkCol_leaf f₁ hℓc y.2, hmkCol_leaf f₂ hℓc y.2, hnonleaf (par ℓ) hnl]
          · have hnanc : ¬isAnc a.1 w.1 := hT_walk_nondesc har hreach
            have hℓc : ℓ ∈ chL w.1 := by
              rw [hleafInt_chL_eq hwl]
              exact Finset.mem_filter.mpr ⟨hℓN, (hmem_L ℓ).mpr hℓI⟩
            rw [hmkCol_leaf f₁ hℓc y.2, hmkCol_leaf f₂ hℓc y.2, hnotanc w.1 hwl hnanc]
        let spineStepProp : I → Option I → (V → V → V → Fin m) → Prop := fun a excl f =>
          let sibs := (T.neighborFinset a).filter (fun v => v ≠ parI a ∧ some v ≠ excl)
          (∀ v ∈ sibs, GoodAt a v f ∧
            iCode G T hT_tree (mkCol f) a (some a) v ≠
              iCode G T hT_tree (mkCol f) a (some a) (parI a)) ∧
          (∀ v₁ ∈ sibs, ∀ v₂ ∈ sibs,
            iCode G T hT_tree (mkCol f) a (some a) v₁ =
              iCode G T hT_tree (mkCol f) a (some a) v₂ → v₁ = v₂)
        have hspine_build : ∀ (d : ℕ) (a : I) (excl : Option I),
            dep a.1 = d → (∀ e : I, excl = some e → e.1 ∈ chI a.1) →
            ∃ f : V → V → V → Fin m,
              (∀ w : V, w ∉ leavesInt → f w = baseF w) ∧
              (∀ u ∈ I, LeafInj u f) ∧
              (a ≠ rI → spineStepProp a excl f) ∧
              (∀ (b : I), isAnc b.1 a.1 → b ≠ a → b ≠ rI →
                ∃ c : I, c.1 ∈ chI b.1 ∧ isAnc c.1 a.1 ∧ spineStepProp b (some c) f) := by
          intro d
          induction d with
          | zero =>
            intro a _ hd _
            have har : a = rI := Subtype.ext (by
              by_contra hnr; have := (hstep a.1 hnr).2; omega)
            subst har
            refine ⟨baseF, fun _ _ => rfl, hbaseF_inj, fun h => absurd rfl h, ?_⟩
            intro b hbr hbne _
            have h0 : dep b.1 = 0 := by have := hbr.1; change dep b.1 ≤ dep r at this; omega
            have hbr' : b = rI := Subtype.ext (by
              by_contra hnr; have := (hstep b.1 hnr).2; omega)
            exact absurd hbr' hbne
          | succ d ihd =>
            intro a excl hd hexcl
            have ha_ne : a.1 ≠ r := fun h0 => by rw [h0, hdep_r] at hd; omega
            have har : a ≠ rI := fun h0 => ha_ne (congrArg Subtype.val h0)
            let pa : I := parI a
            have hpa_val : pa.1 = par a.1 := by simp only [pa, parI, ha_ne, ↓reduceDIte]
            have hdpa : dep pa.1 = d := by
              have := (hstep a.1 ha_ne).2; rw [hpa_val]; omega
            have ha_chI : a.1 ∈ chI pa.1 :=
              Finset.mem_filter.mpr ⟨(hmem_ch pa.1 a.1).mpr ⟨ha_ne, hpa_val.symm⟩, a.2⟩
            obtain ⟨f₀, hf₀_nl, hf₀_inj, hf₀_pa, hf₀_anc⟩ :=
              ihd pa (some a) hdpa (fun e he => by rw [← Option.some.inj he]; exact ha_chI)
            let sibs : Finset I :=
              (T.neighborFinset a).filter (fun v => v ≠ parI a ∧ some v ≠ excl)
            have hsibs_chI : ∀ v ∈ sibs, v.1 ∈ chI a.1 ∧ isAnc a.1 v.1 ∧ a ≠ v := by
              intro v hv
              obtain ⟨hvN, hvne_p, -⟩ := Finset.mem_filter.mp hv
              rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hvN with ⟨_, hpa'⟩ | ⟨hvr, hpv⟩
              · exact absurd (Subtype.ext (by
                  simp only [parI, ha_ne, ↓reduceDIte]; exact hpa'.symm)) hvne_p
              · exact ⟨Finset.mem_filter.mpr ⟨(hmem_ch a.1 v.1).mpr ⟨hvr, hpv⟩, v.2⟩,
                  hpv ▸ isAncFn_par (hstep v.1 hvr).2,
                  fun h0 => ((SimpleGraph.mem_neighborFinset _ _ _).mp hvN).ne h0⟩
            have hsibs_card : sibs.card + 1 ≤ M := by
              have hp_in : parI a ∈ T.neighborFinset a :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr (hT_adj_parI a har).symm
              have hsub : insert (parI a) sibs ⊆ T.neighborFinset a := fun v hv => by
                rcases Finset.mem_insert.mp hv with rfl | hvs
                · exact hp_in
                · exact (Finset.mem_filter.mp hvs).1
              have hp_not : parI a ∉ sibs := fun h => (Finset.mem_filter.mp h).2.1 rfl
              have hle1 := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hp_not] at hle1
              have hle2 : (T.neighborFinset a).card ≤ G.degree a.1 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                refine Finset.card_le_card_of_injOn Subtype.val
                  (fun v hv => (SimpleGraph.mem_neighborFinset _ _ _).mpr
                    (hT_le_G a v ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)))
                  (fun _ _ _ _ h => Subtype.ext h)
              have := hdeg_le a.1
              omega
            let fc := iCode G T hT_tree (mkCol f₀) a (some a) (parI a)
            obtain ⟨f, hf_out, hf_in, hf_inj⟩ :=
              hsplice_sibs f₀ a a sibs {fc} hsibs_chI (by rw [Finset.card_singleton]; omega)
            have hf_nl : ∀ w : V, w ∉ leavesInt → f w = baseF w := fun w hnw =>
              (hf_out w (fun ⟨_, _, hwl, _⟩ => hnw hwl)).trans (hf₀_nl w hnw)
            have hf_notanc_a : ∀ w ∈ leavesInt, ¬isAnc a.1 w → f w = f₀ w := fun w _ hna =>
              hf_out w (fun ⟨v, hvs, _, hvw⟩ => hna (isAncFn_trans (hsibs_chI v hvs).2.1 hvw))
            have hf_linj : ∀ u ∈ I, LeafInj u f := by
              intro u hu
              by_cases hex : ∃ v ∈ sibs, u ∈ leavesInt ∧ isAnc v.1 u
              · obtain ⟨v, hvs, hul, hvu⟩ := hex
                exact (hf_in v hvs).1.1 u hul hvu
              · have heq := hf_out u hex
                intro ℓ₁ h1 ℓ₂ h2 hnb hfeq
                refine hf₀_inj u hu ℓ₁ h1 ℓ₂ h2 hnb fun y hy => ?_
                rw [← heq]; exact hfeq y hy
            have hpres_step : ∀ (b c : I), b ≠ rI → c.1 ∈ chI b.1 → isAnc c.1 a.1 →
                spineStepProp b (some c) f₀ → spineStepProp b (some c) f := by
              intro b c hbr hcm hca ⟨h1, h2⟩
              have hb_ne : b.1 ≠ r := fun h0 => hbr (Subtype.ext h0)
              obtain ⟨hcr, hpc⟩ := (hmem_ch b.1 c.1).mp (Finset.mem_filter.mp hcm).1
              have hdc : dep c.1 = dep b.1 + 1 := by
                have := (hstep c.1 hcr).2; rw [hpc] at this; omega
              have hbc : isAnc b.1 c.1 := hpc ▸ isAncFn_par (hstep c.1 hcr).2
              have hba : isAnc b.1 a.1 := isAncFn_trans hbc hca
              have hfc_eq : iCode G T hT_tree (mkCol f) b (some b) (parI b) =
                  iCode G T hT_tree (mkCol f₀) b (some b) (parI b) :=
                hiCode_up_congr b hbr
                  (fun w hnw => (hf_nl w hnw).trans (hf₀_nl w hnw).symm)
                  (fun w hwl hnbw => hf_notanc_a w hwl (fun haw => hnbw (isAncFn_trans hba haw)))
              let sb := (T.neighborFinset b).filter (fun v => v ≠ parI b ∧ some v ≠ some c)
              have hsb_eq : ∀ v ∈ sb,
                  v ≠ rI ∧ parI v = b ∧ (∀ w ∈ leavesInt, isAnc v.1 w → f w = f₀ w) := by
                intro v hv
                obtain ⟨hvN, hvp, hvc⟩ := Finset.mem_filter.mp hv
                rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hvN with ⟨_, hpb⟩ | ⟨hvr, hpv⟩
                · exact absurd (Subtype.ext (by
                    simp only [parI, hb_ne, ↓reduceDIte]; exact hpb.symm)) hvp
                · have hdv : dep v.1 = dep b.1 + 1 := by
                    have := (hstep v.1 hvr).2; rw [hpv] at this; omega
                  refine ⟨fun h0 => hvr (congrArg Subtype.val h0),
                    Subtype.ext (by simp only [parI, hvr, ↓reduceDIte, hpv]),
                    fun w hwl hvw => hf_notanc_a w hwl fun haw => hvc (congrArg some ?_)⟩
                  exact Subtype.ext (isAncFn_of_eq_dep hvw (isAncFn_trans hca haw)
                    (hdv.trans hdc.symm))
              have hsb_code : ∀ v ∈ sb, iCode G T hT_tree (mkCol f) b (some b) v =
                  iCode G T hT_tree (mkCol f₀) b (some b) v := by
                intro v hv
                obtain ⟨hvr, hpv, hfw⟩ := hsb_eq v hv
                have hc0 := hiCode_sub_congr b v hvr hfw
                rwa [hpv] at hc0
              refine ⟨fun v hv => ⟨hGoodAt_congr (hsb_eq v hv).1
                  (fun w hwl hvw => ((hsb_eq v hv).2.2 w hwl hvw).symm) (h1 v hv).1, ?_⟩,
                fun v₁ hv₁ v₂ hv₂ hc' =>
                  h2 v₁ hv₁ v₂ hv₂ (((hsb_code v₁ hv₁).symm.trans hc').trans (hsb_code v₂ hv₂))⟩
              rw [hsb_code v hv, hfc_eq]
              exact (h1 v hv).2
            have ha_step : spineStepProp a excl f := by
              have hfc_eq : iCode G T hT_tree (mkCol f) a (some a) (parI a) = fc :=
                hiCode_up_congr a har
                  (fun w hnw => (hf_nl w hnw).trans (hf₀_nl w hnw).symm)
                  hf_notanc_a
              refine ⟨fun v hv => ⟨(hf_in v hv).1, ?_⟩, hf_inj⟩
              rw [hfc_eq]
              exact fun h => (hf_in v hv).2 (Finset.mem_singleton.mpr h)
            refine ⟨f, hf_nl, hf_linj, fun _ => ha_step, ?_⟩
            intro b hba hbne hbr
            have hbpa : isAnc b.1 pa.1 := by
              rw [hpa_val]
              exact isAncFn_strict_to_par (hstep a.1 ha_ne).2 hba (fun h => hbne (Subtype.ext h))
            by_cases hbpa_eq : b = pa
            · rw [hbpa_eq] at hbr ⊢
              exact ⟨a, ha_chI, isAncFn_refl _ _ _,
                hpres_step pa a hbr ha_chI (isAncFn_refl _ _ _) (hf₀_pa hbr)⟩
            · obtain ⟨c, hcm, hcpa, hcstep⟩ := hf₀_anc b hbpa hbpa_eq hbr
              have hpa_a : isAnc pa.1 a.1 := hpa_val ▸ isAncFn_par (hstep a.1 ha_ne).2
              exact ⟨c, hcm, isAncFn_trans hcpa hpa_a,
                hpres_step b c hbr hcm (isAncFn_trans hcpa hpa_a) hcstep⟩
        have hspine_fix : ∀ (f : V → V → V → Fin m) (z : I) (excl : Option I),
            z ≠ rI →
            spineStepProp z excl f →
            (∀ (b : I), isAnc b.1 z.1 → b ≠ z → b ≠ rI →
              ∃ c : I, c.1 ∈ chI b.1 ∧ isAnc c.1 z.1 ∧ spineStepProp b (some c) f) →
            ∀ (φ : G ≃g G) (hφc : ∀ e ∈ G.edgeSet, mkCol f (e.map φ) = mkCol f e)
              (ψ : T ≃g T) (hψ : ∀ a : I, (ψ a).1 = φ a.1),
              ψ z = z → (∀ e : I, excl = some e → ψ e = e ∧ ∀ x : I, isAnc e.1 x.1 → ψ x = x) →
              ∀ x : I, ψ x = x := by
          intro f z excl hzr hz_step hanc_step φ hφc ψ hψ hψz hexcl_fix
          have hstep_apply : ∀ (a : I) (ex : Option I), a ≠ rI →
              spineStepProp a ex f → ψ a = a → (∀ e : I, ex = some e → ψ e = e) →
              ψ (parI a) = parI a ∧
                ∀ v ∈ (T.neighborFinset a).filter (fun v => v ≠ parI a ∧ some v ≠ ex),
                  ∀ x : I, isAnc v.1 x.1 → ψ x = x := by
            intro a ex har ⟨hs1, hs2⟩ hψa hex_fix
            let sa := (T.neighborFinset a).filter (fun v => v ≠ parI a ∧ some v ≠ ex)
            let Sa := (T.neighborFinset a).filter (fun v => some v ≠ ex)
            have hSa_map : ∀ u ∈ Sa, ψ u ∈ Sa := by
              intro u hu
              obtain ⟨huN, hune⟩ := Finset.mem_filter.mp hu
              refine Finset.mem_filter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, fun hEq => hune ?_⟩
              · rw [← hψa]; exact ψ.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp huN)
              · cases ex with
                | none => contradiction
                | some e =>
                  have he := hex_fix e rfl
                  have hue : ψ u = ψ e := (Option.some.inj hEq).trans he.symm
                  exact congrArg some (ψ.injective hue)
            have hcode_eq : ∀ u : I,
                iCode G T hT_tree (mkCol f) a (some a) (ψ u) =
                  iCode G T hT_tree (mkCol f) a (some a) u := by
              intro u
              have hc := iCode_equivariant G T hT_tree (mkCol f) φ hφc ψ hψ a (some a) u
              simp only [Option.map_some, hψa] at hc
              exact hc
            have hψpa : ψ (parI a) = parI a := by
              have hadj : T.Adj a (ψ (parI a)) := by
                have ha0 := ψ.map_rel_iff.mpr (hT_adj_parI a har).symm
                rwa [hψa] at ha0
              by_cases heq : ψ (parI a) = parI a
              · exact heq
              · by_cases hex_eq : some (ψ (parI a)) = ex
                · cases ex with
                  | none => contradiction
                  | some e =>
                    have hpe : ψ (parI a) = e := Option.some.inj hex_eq
                    have hfe : ψ e = e := hex_fix e rfl
                    exact absurd (ψ.injective (hpe.trans hfe.symm))
                      (fun hpae => heq (hpe.trans hpae.symm))
                · have hmem : ψ (parI a) ∈ sa := Finset.mem_filter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, heq, hex_eq⟩
                  exact absurd (hcode_eq (parI a)) (hs1 _ hmem).2
            refine ⟨hψpa, fun v hv x hvx => ?_⟩
            have hvSa : v ∈ Sa := Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.2⟩
            have hfvSa : ψ v ∈ Sa := hSa_map v hvSa
            have hfv_ne_p : ψ v ≠ parI a := fun hEq =>
              (Finset.mem_filter.mp hv).2.1 (ψ.injective (hEq.trans hψpa.symm))
            have hfv_sa : ψ v ∈ sa := Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hfvSa).1, hfv_ne_p, (Finset.mem_filter.mp hfvSa).2⟩
            have hψv : ψ v = v := hs2 (ψ v) hfv_sa v hv (hcode_eq v)
            have ha_ne : a.1 ≠ r := fun h0 => har (Subtype.ext h0)
            obtain ⟨hvN, hvp, -⟩ := Finset.mem_filter.mp hv
            have hvr_p : v ≠ rI ∧ parI v = a := by
              rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hvN with ⟨_, hpa'⟩ | ⟨hvr, hpv⟩
              · exact absurd (Subtype.ext (by
                  simp only [parI, ha_ne, ↓reduceDIte]; exact hpa'.symm)) hvp
              · exact ⟨fun h0 => hvr (congrArg Subtype.val h0),
                  Subtype.ext (by simp only [parI, hvr, ↓reduceDIte, hpv])⟩
            exact hGoodAt_fix φ hφc ψ hψ hvr_p.1 (hs1 v hv).1 hψa hψv
              (by rw [hvr_p.2]; exact hψa) x hvx
          have hanc_fixed : ∀ (k : ℕ) (b : I), isAnc b.1 z.1 → dep z.1 - dep b.1 ≤ k →
              ψ b = b := by
            intro k
            induction k with
            | zero =>
              intro b hbz hdk
              have heq : b = z := Subtype.ext
                (isAncFn_of_eq_dep hbz (isAncFn_refl _ _ _) (by have := hbz.1; omega))
              exact heq ▸ hψz
            | succ k ihk =>
              intro b hbz hdk
              rcases eq_or_ne b z with rfl | hne
              · exact hψz
              have hlt : dep b.1 < dep z.1 := by
                rcases eq_or_lt_of_le hbz.1 with heq | hlt'
                · exact absurd (Subtype.ext (isAncFn_of_eq_dep hbz (isAncFn_refl _ _ _) heq)) hne
                · exact hlt'
              let cV : V := par^[dep z.1 - dep b.1 - 1] z.1
              have hit : ∀ j : ℕ, j ≤ dep z.1 → dep (par^[j] z.1) = dep z.1 - j := by
                intro j
                induction j with
                | zero => intro _; simp
                | succ j ihj =>
                  intro hj; rw [Function.iterate_succ_apply']
                  have hp := ihj (by omega)
                  have hnr : par^[j] z.1 ≠ r := fun h0 => by rw [h0, hdep_r] at hp; omega
                  have hs := (hstep _ hnr).2; omega
              have hdc : dep cV = dep b.1 + 1 := by
                have := hit (dep z.1 - dep b.1 - 1) (by omega); change dep cV = _ at this; omega
              have hpc : par cV = b.1 := by
                have hsub : dep z.1 - dep b.1 = 1 + (dep z.1 - dep b.1 - 1) := by omega
                have h0 := hbz.2
                rw [hsub, Function.iterate_add_apply, Function.iterate_one] at h0; exact h0
              have hcr : cV ≠ r := fun h0 => by rw [h0, hdep_r] at hdc; omega
              have hcz : isAnc cV z.1 := ⟨by omega, by
                show par^[dep z.1 - dep cV] z.1 = cV
                have hsub : dep z.1 - dep cV = dep z.1 - dep b.1 - 1 := by omega
                rw [hsub]⟩
              let c : I := ⟨cV, hI_anc_closed z.2 hcz⟩
              have hcrI : c ≠ rI := fun h0 => hcr (congrArg Subtype.val h0)
              have hparc : parI c = b :=
                Subtype.ext (by simp only [parI, c, hcr, ↓reduceDIte, hpc])
              have hψc : ψ c = c := ihk c hcz (by change dep z.1 - dep cV ≤ k; omega)
              rw [← hparc]
              by_cases hcz_eq : c = z
              · rw [hcz_eq]
                exact (hstep_apply z excl hzr hz_step hψz
                  (fun e he => (hexcl_fix e he).1)).1
              · obtain ⟨e, hecm, hez, hestep⟩ := hanc_step c hcz hcz_eq hcrI
                have hde : dep e.1 = dep cV + 1 := by
                  obtain ⟨her, hpe⟩ := (hmem_ch c.1 e.1).mp (Finset.mem_filter.mp hecm).1
                  have hse := (hstep e.1 her).2; rw [hpe] at hse; exact hse.symm
                have hψe : ψ e = e := ihk e hez (by
                  have hlez : dep e.1 ≤ dep z.1 := hez.1
                  have hdc' : dep cV = dep b.1 + 1 := hdc
                  omega)
                exact (hstep_apply c (some e) hcrI hestep hψc
                  (fun e' he' => (Option.some.inj he') ▸ hψe)).1
          intro x
          let ancSet : Finset I := Finset.univ.filter (fun b => isAnc b.1 z.1 ∧ isAnc b.1 x.1)
          have hanc_ne : ancSet.Nonempty :=
            ⟨rI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot z.1, hroot x.1⟩⟩
          obtain ⟨b, hb_mem, hb_max⟩ :=
            Finset.exists_max_image ancSet (fun u : I => dep u.1) hanc_ne
          obtain ⟨hbz, hbx⟩ := (Finset.mem_filter.mp hb_mem).2
          have hψb : ψ b = b := hanc_fixed (dep z.1 - dep b.1) b hbz (le_refl _)
          by_cases hbx_eq : b = x
          · exact hbx_eq ▸ hψb
          · have hbr : b ≠ rI := by
              intro hEq
              subst hEq
              have hxr : x.1 ≠ r := fun h0 => hbx_eq (Subtype.ext h0.symm)
              have hzr' : z.1 ≠ r := fun h0 => hzr (Subtype.ext h0)
              have hr₁_anc : ∀ y : V, y ≠ r → isAnc r₁ y := by
                intro y hyr
                have hdy : 1 ≤ dep y := by have := (hstep y hyr).2; omega
                let c : V := par^[dep y - 1] y
                have hit : ∀ j : ℕ, j ≤ dep y → dep (par^[j] y) = dep y - j := by
                  intro j
                  induction j with
                  | zero => intro _; simp
                  | succ j ihj =>
                    intro hj; rw [Function.iterate_succ_apply']
                    have hp := ihj (by omega)
                    have hnr : par^[j] y ≠ r := fun h0 => by rw [h0, hdep_r] at hp; omega
                    have hs := (hstep _ hnr).2; omega
                have hdc : dep c = 1 := by
                  have := hit (dep y - 1) (by omega); change dep c = _ at this; omega
                have hcr : c ≠ r := fun h0 => by rw [h0, hdep_r] at hdc; omega
                have hpc : par c = r := by
                  have hs := (hstep c hcr).2
                  by_contra hnr; have := (hstep (par c) hnr).2; omega
                exact (hr₁_uniq c hcr hpc) ▸ ⟨by omega, by rw [hdc]⟩
              have hr₁_in : r₁I ∈ ancSet := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hr₁_anc z.1 hzr', hr₁_anc x.1 hxr⟩
              have hle := hb_max r₁I hr₁_in
              have hdr₁ := (hstep r₁ hr₁_ne).2
              change dep r₁ ≤ dep r at hle
              rw [hr₁_par, hdep_r] at hdr₁; rw [hdep_r] at hle
              omega
            have hltx : dep b.1 < dep x.1 := by
              rcases eq_or_lt_of_le hbx.1 with heq | hlt'
              · exact absurd (Subtype.ext (isAncFn_of_eq_dep hbx (isAncFn_refl _ _ _) heq)) hbx_eq
              · exact hlt'
            let vV : V := par^[dep x.1 - dep b.1 - 1] x.1
            have hitx : ∀ j : ℕ, j ≤ dep x.1 → dep (par^[j] x.1) = dep x.1 - j := by
              intro j
              induction j with
              | zero => intro _; simp
              | succ j ihj =>
                intro hj; rw [Function.iterate_succ_apply']
                have hp := ihj (by omega)
                have hnr : par^[j] x.1 ≠ r := fun h0 => by rw [h0, hdep_r] at hp; omega
                have hs := (hstep _ hnr).2; omega
            have hdv : dep vV = dep b.1 + 1 := by
              have := hitx (dep x.1 - dep b.1 - 1) (by omega); change dep vV = _ at this; omega
            have hpv : par vV = b.1 := by
              have hsub : dep x.1 - dep b.1 = 1 + (dep x.1 - dep b.1 - 1) := by omega
              have h0 := hbx.2
              rw [hsub, Function.iterate_add_apply, Function.iterate_one] at h0; exact h0
            have hvr : vV ≠ r := fun h0 => by rw [h0, hdep_r] at hdv; omega
            have hvx : isAnc vV x.1 := ⟨by omega, by
              show par^[dep x.1 - dep vV] x.1 = vV
              have hsub : dep x.1 - dep vV = dep x.1 - dep b.1 - 1 := by omega
              rw [hsub]⟩
            let v : I := ⟨vV, hI_anc_closed x.2 hvx⟩
            have hbv_adj : T.Adj b v := Or.inr ⟨hvr, hpv⟩
            have hv_ne_pb : v ≠ parI b := by
              intro hEq
              have hb_ne : b.1 ≠ r := fun h0 => hbr (Subtype.ext h0)
              have h1 := (hstep b.1 hb_ne).2
              have hvpb : vV = par b.1 := by
                have := congrArg Subtype.val hEq
                simp only [parI, v, hb_ne, ↓reduceDIte] at this; exact this
              rw [hvpb] at hdv; omega
            by_cases hbz_eq : b = z
            · subst hbz_eq
              by_cases hv_ex : some v = excl
              · cases excl with
                | none => contradiction
                | some e =>
                  have hve : v = e := Option.some.inj hv_ex
                  exact (hexcl_fix e rfl).2 x (hve ▸ hvx)
              · have hv_mem : v ∈ (T.neighborFinset b).filter
                    (fun u => u ≠ parI b ∧ some u ≠ excl) :=
                  Finset.mem_filter.mpr
                    ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbv_adj, hv_ne_pb, hv_ex⟩
                exact (hstep_apply b excl hzr hz_step hψz
                  (fun e he => (hexcl_fix e he).1)).2 v hv_mem x hvx
            · obtain ⟨c, hcm, hcz, hcstep⟩ := hanc_step b hbz hbz_eq hbr
              have hvc : v ≠ c := by
                intro hEq
                have hv_in : v ∈ ancSet :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ hcz, hvx⟩
                have hle := hb_max v hv_in
                change dep vV ≤ dep b.1 at hle; omega
              have hψc : ψ c = c := hanc_fixed (dep z.1 - dep c.1) c hcz (le_refl _)
              have hv_mem : v ∈ (T.neighborFinset b).filter
                  (fun u => u ≠ parI b ∧ some u ≠ some c) :=
                Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbv_adj, hv_ne_pb,
                  fun h => hvc (Option.some.inj h)⟩
              exact (hstep_apply b (some c) hbr hcstep hψb
                (fun e he => (Option.some.inj he) ▸ hψc)).2 v hv_mem x hvx
        obtain ⟨hcenter, hcenter_deg⟩ := tree_center_structure (Fintype.card I) T rfl hT_tree
        have hr_not_center : rI ∉ treeCenter T := fun hrc => by
          have := hcenter_deg hcardI_ge3 rI hrc
          rw [hT_deg_r] at this; omega
        rcases hcenter with ⟨z, hz⟩ | ⟨z₁, z₂, hadj12, hz⟩
        · have hzr : z ≠ rI := fun h => hr_not_center (h ▸ hz ▸ Set.mem_singleton z)
          obtain ⟨f, -, hlinj, hz_step_imp, hanc_step⟩ :=
            hspine_build (dep z.1) z none rfl (fun _ h => by cases h)
          refine ⟨mkCol f, (I : Set V), hfinish_aut f hlinj ?_, hblueTrunk f⟩
          intro φ hφc u hu
          obtain ⟨ψ, hψ⟩ := haut_restrict f φ hφc
          have hψz : ψ z = z := by
            have hm : ψ z ∈ treeCenter T := treeCenter_map_mem ψ (hz ▸ Set.mem_singleton z)
            rw [hz, Set.mem_singleton_iff] at hm
            exact hm
          have hfx := hspine_fix f z none hzr (hz_step_imp hzr) hanc_step φ hφc ψ hψ hψz
            (fun _ h => by cases h) ⟨u, hu⟩
          exact (hψ ⟨u, hu⟩).symm.trans (congrArg Subtype.val hfx)
        · have hex_pair : ∃ a b : I, treeCenter T = {a, b} ∧ a ≠ rI ∧ b.1 ∈ chI a.1 := by
            rcases hadj12 with ⟨hz1r, hpz1⟩ | ⟨hz2r, hpz2⟩
            · refine ⟨z₂, z₁, by rw [hz, Set.pair_comm], ?_,
                Finset.mem_filter.mpr ⟨(hmem_ch z₂.1 z₁.1).mpr ⟨hz1r, hpz1⟩, z₁.2⟩⟩
              exact fun h =>
                hr_not_center (h ▸ hz ▸ Set.mem_insert_of_mem z₁ (Set.mem_singleton z₂))
            · refine ⟨z₁, z₂, hz, ?_,
                Finset.mem_filter.mpr ⟨(hmem_ch z₁.1 z₂.1).mpr ⟨hz2r, hpz2⟩, z₂.2⟩⟩
              exact fun h => hr_not_center (h ▸ hz ▸ Set.mem_insert z₁ {z₂})
          obtain ⟨a, b, hZ, har, hb_chI⟩ := hex_pair
          obtain ⟨hbr_v, hpb⟩ := (hmem_ch a.1 b.1).mp (Finset.mem_filter.mp hb_chI).1
          have hbr : b ≠ rI := fun h => hbr_v (congrArg Subtype.val h)
          have hpar_b : parI b = a :=
            Subtype.ext (by simp only [parI, hbr_v, ↓reduceDIte, hpb])
          have hab_anc : isAnc a.1 b.1 := hpb ▸ isAncFn_par (hstep b.1 hbr_v).2
          have hab_ne : a ≠ b := fun h => by
            have hs := (hstep b.1 hbr_v).2
            rw [hpb, congrArg Subtype.val h] at hs; omega
          obtain ⟨f₀, hf₀_nl, hf₀_inj, ha_step_imp, hanc_step₀⟩ :=
            hspine_build (dep a.1) a (some b) rfl
              (fun e he => (Option.some.inj he) ▸ hb_chI)
          let fc_swap := iCode G T hT_tree (mkCol f₀) b (some b) a
          obtain ⟨f, hf_out, hf_in, -⟩ :=
            hsplice_sibs f₀ a a {b} {fc_swap}
              (fun v hv => by
                rw [Finset.mem_singleton.mp hv]
                exact ⟨hb_chI, hab_anc, hab_ne⟩)
              (by rw [Finset.card_singleton, Finset.card_singleton]; omega)
          have hf_nl : ∀ w : V, w ∉ leavesInt → f w = baseF w := fun w hnw =>
            (hf_out w (fun ⟨_, _, hwl, _⟩ => hnw hwl)).trans (hf₀_nl w hnw)
          have hf_notanc_b : ∀ w ∈ leavesInt, ¬isAnc b.1 w → f w = f₀ w := fun w _ hnbw =>
            hf_out w (fun ⟨v, hv, _, hvw⟩ => hnbw ((Finset.mem_singleton.mp hv) ▸ hvw))
          have hf_linj : ∀ u ∈ I, LeafInj u f := by
            intro u hu
            by_cases hex : ∃ v ∈ ({b} : Finset I), u ∈ leavesInt ∧ isAnc v.1 u
            · obtain ⟨v, hv, hul, hvu⟩ := hex
              exact (hf_in v hv).1.1 u hul hvu
            · have heq := hf_out u hex
              intro ℓ₁ h1 ℓ₂ h2 hnb hfeq
              refine hf₀_inj u hu ℓ₁ h1 ℓ₂ h2 hnb fun y hy => ?_
              rw [← heq]; exact hfeq y hy
          have hpres_b : ∀ (u c : I), u ≠ rI → c.1 ∈ chI u.1 → isAnc c.1 b.1 →
              spineStepProp u (some c) f₀ → spineStepProp u (some c) f := by
            intro u c hur hcm hcb ⟨h1, h2⟩
            have hu_ne : u.1 ≠ r := fun h0 => hur (Subtype.ext h0)
            obtain ⟨hcr, hpc⟩ := (hmem_ch u.1 c.1).mp (Finset.mem_filter.mp hcm).1
            have hdc : dep c.1 = dep u.1 + 1 := by
              have := (hstep c.1 hcr).2; rw [hpc] at this; omega
            have hub : isAnc u.1 b.1 :=
              isAncFn_trans (hpc ▸ isAncFn_par (hstep c.1 hcr).2) hcb
            have hfc_eq : iCode G T hT_tree (mkCol f) u (some u) (parI u) =
                iCode G T hT_tree (mkCol f₀) u (some u) (parI u) :=
              hiCode_up_congr u hur
                (fun w hnw => (hf_nl w hnw).trans (hf₀_nl w hnw).symm)
                (fun w hwl hnuw => hf_notanc_b w hwl (fun hbw => hnuw (isAncFn_trans hub hbw)))
            let su := (T.neighborFinset u).filter (fun v => v ≠ parI u ∧ some v ≠ some c)
            have hsu_eq : ∀ v ∈ su,
                v ≠ rI ∧ parI v = u ∧ (∀ w ∈ leavesInt, isAnc v.1 w → f w = f₀ w) := by
              intro v hv
              obtain ⟨hvN, hvp, hvc⟩ := Finset.mem_filter.mp hv
              rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hvN with ⟨_, hpu⟩ | ⟨hvr, hpv⟩
              · exact absurd (Subtype.ext (by
                  simp only [parI, hu_ne, ↓reduceDIte]; exact hpu.symm)) hvp
              · have hdv : dep v.1 = dep u.1 + 1 := by
                  have := (hstep v.1 hvr).2; rw [hpv] at this; omega
                refine ⟨fun h0 => hvr (congrArg Subtype.val h0),
                  Subtype.ext (by simp only [parI, hvr, ↓reduceDIte, hpv]),
                  fun w hwl hvw => hf_notanc_b w hwl fun hbw => hvc (congrArg some ?_)⟩
                exact Subtype.ext (isAncFn_of_eq_dep hvw (isAncFn_trans hcb hbw)
                  (hdv.trans hdc.symm))
            have hsu_code : ∀ v ∈ su, iCode G T hT_tree (mkCol f) u (some u) v =
                iCode G T hT_tree (mkCol f₀) u (some u) v := by
              intro v hv
              obtain ⟨hvr, hpv, hfw⟩ := hsu_eq v hv
              have hc0 := hiCode_sub_congr u v hvr hfw; rwa [hpv] at hc0
            refine ⟨fun v hv => ⟨hGoodAt_congr (hsu_eq v hv).1
                (fun w hwl hvw => ((hsu_eq v hv).2.2 w hwl hvw).symm) (h1 v hv).1, ?_⟩,
              fun v₁ hv₁ v₂ hv₂ hc' =>
                h2 v₁ hv₁ v₂ hv₂ (((hsu_code v₁ hv₁).symm.trans hc').trans (hsu_code v₂ hv₂))⟩
            rw [hsu_code v hv, hfc_eq]; exact (h1 v hv).2
          have ha_step : spineStepProp a (some b) f :=
            hpres_b a b har hb_chI (isAncFn_refl _ _ _) (ha_step_imp har)
          have hanc_step : ∀ (u : I), isAnc u.1 a.1 → u ≠ a → u ≠ rI →
              ∃ c : I, c.1 ∈ chI u.1 ∧ isAnc c.1 a.1 ∧ spineStepProp u (some c) f := by
            intro u hua hune hur
            obtain ⟨c, hcm, hca, hcstep⟩ := hanc_step₀ u hua hune hur
            exact ⟨c, hcm, hca, hpres_b u c hur hcm (isAncFn_trans hca hab_anc) hcstep⟩
          obtain ⟨hb_good, hb_avoid⟩ := hf_in b (Finset.mem_singleton_self b)
          have hswap_eq : iCode G T hT_tree (mkCol f) b (some b) a = fc_swap := by
            change iCode G T hT_tree (mkCol f) b (some b) a =
              iCode G T hT_tree (mkCol f₀) b (some b) a
            rw [← hpar_b]
            exact hiCode_up_congr b hbr
              (fun w hnw => (hf_nl w hnw).trans (hf₀_nl w hnw).symm)
              hf_notanc_b
          refine ⟨mkCol f, (I : Set V), hfinish_aut f hf_linj ?_, hblueTrunk f⟩
          intro φ hφc u hu
          obtain ⟨ψ, hψ⟩ := haut_restrict f φ hφc
          have ha_in : ψ a ∈ ({a, b} : Set I) :=
            hZ ▸ treeCenter_map_mem ψ (hZ ▸ Set.mem_insert a {b})
          have hb_in : ψ b ∈ ({a, b} : Set I) :=
            hZ ▸ treeCenter_map_mem ψ (hZ ▸ Set.mem_insert_of_mem a (Set.mem_singleton b))
          have hψa : ψ a = a := by
            rcases ha_in with h | h
            · exact h
            · exfalso
              have hψb : ψ b = a := by
                rcases hb_in with h' | h'
                · exact h'
                · exact absurd (ψ.injective (h.trans h'.symm)) hab_ne
              have hcode := iCode_equivariant G T hT_tree (mkCol f) φ hφc ψ hψ a (some a) b
              rw [Option.map_some, h, hψb] at hcode
              have hcode' : iCode G T hT_tree (mkCol f) a (some a) b = fc_swap :=
                hcode.symm.trans hswap_eq
              exact hb_avoid (Finset.mem_singleton.mpr hcode')
          have hψb : ψ b = b := by
            rcases hb_in with h | h
            · exact absurd (ψ.injective (h.trans hψa.symm)) hab_ne.symm
            · exact h
          have hfx := hspine_fix f a (some b) har ha_step hanc_step φ hφc ψ hψ hψa
            (fun e he => by
              have heb : e = b := (Option.some.inj he).symm
              subst heb
              exact ⟨hψb, fun x hbx =>
                hGoodAt_fix φ hφc ψ hψ hbr hb_good hψa hψb (by rw [hpar_b]; exact hψa) x hbx⟩)
            ⟨u, hu⟩
          exact (hψ ⟨u, hu⟩).symm.trans (congrArg Subtype.val hfx)

private theorem two_le_ceil_rpow_and_le_pow {δ Δ : ℕ} (hδ : 2 ≤ δ) (hΔ : δ ≤ Δ) :
    2 ≤ ⌈(Δ : ℝ) ^ ((1 : ℝ) / (δ : ℝ))⌉₊ ∧
      Δ ≤ ⌈(Δ : ℝ) ^ ((1 : ℝ) / (δ : ℝ))⌉₊ ^ δ := by
  let m : ℕ := ⌈(Δ : ℝ) ^ ((1 : ℝ) / (δ : ℝ))⌉₊
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_gt1 : (1 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 1 < Δ)
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / (δ : ℝ) := div_pos one_pos hδ_pos
  have hrpow_gt1 : (1 : ℝ) < (Δ : ℝ) ^ ((1 : ℝ) / (δ : ℝ)) :=
    Real.one_lt_rpow hΔ_gt1 hinv_pos
  have hrpow_nonneg : (0 : ℝ) ≤ (Δ : ℝ) ^ ((1 : ℝ) / (δ : ℝ)) :=
    le_trans zero_le_one (le_of_lt hrpow_gt1)
  have h1_lt_m : 1 < m := Nat.lt_ceil.mpr (by exact_mod_cast hrpow_gt1)
  have hle_m : (Δ : ℝ) ^ ((1 : ℝ) / (δ : ℝ)) ≤ (m : ℝ) := Nat.le_ceil _
  have hpow_eq : ((Δ : ℝ) ^ ((1 : ℝ) / (δ : ℝ))) ^ δ = (Δ : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Δ),
      one_div_mul_cancel (ne_of_gt hδ_pos), Real.rpow_one]
  have hΔ_le : (Δ : ℝ) ≤ ((m : ℝ) ^ δ) := by
    rw [← hpow_eq]
    exact pow_le_pow_left₀ hrpow_nonneg hle_m δ
  exact ⟨by omega, by exact_mod_cast hΔ_le⟩

/-- **Finite Connected Distinguishing Index Theorem** (resolving the finite case of the conjecture
of Pilsniak and Wozniak, Alikhani and Soltani 2017, Imrich, Kalinowski, Pilsniak, and Wozniak
2020 Conjecture 1.6, first part, and Lehner, Pilsniak, and Stawiski 2020 Section 1, first
part). Every finite simple connected graph `G` with minimum degree `2 <= G.minDegree` admits a
distinguishing edge-colouring using `1 + ceil(Delta^{1/delta})` colours. -/
theorem connected_distinguishing_le_one_add_ceil_rpow (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hmin : 2 ≤ G.minDegree) :
    ∃ c : Sym2 V → Fin (1 + ⌈(G.maxDegree : ℝ) ^ ((1 : ℝ) / G.minDegree)⌉₊),
      IsDistinguishing G c := by
  let m : ℕ := ⌈(G.maxDegree : ℝ) ^ ((1 : ℝ) / G.minDegree)⌉₊
  obtain ⟨hm, hmax⟩ := two_le_ceil_rpow_and_le_pow hmin (SimpleGraph.minDegree_le_maxDegree G)
  obtain ⟨c, -, hc, -⟩ := exists_distinguishing_of_maxDegree_le_pow V G m hconn hmin hm hmax
  let cast : Fin (m + 1) ≃ Fin (1 + m) := finCongr (Nat.add_comm m 1)
  refine ⟨fun e => cast (c e), fun φ hφ => hc φ fun e he => cast.injective (hφ e he)⟩

private theorem biconnected_two_le_minDegree {V : Type} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbi : IsBiconnected G) :
    2 ≤ G.minDegree := by
  obtain ⟨hcard, hconn, hdel⟩ := hbi
  have : Nonempty V := hconn.nonempty
  refine G.le_minDegree_of_forall_le_degree 2 fun v => ?_
  by_contra hlt
  have hle1 : G.degree v ≤ 1 := by omega
  by_cases hd0 : G.degree v = 0
  · obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact hvw rfl
    | cons hadj _ =>
      have := hadj.degree_pos_left
      omega
  · have hd1 : G.degree v = 1 := by omega
    classical
    obtain ⟨u, hvu, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hd1
    have hcard_gt2 : ({v, u} : Finset V).card < (Finset.univ : Finset V).card := by
      have := Finset.card_le_two (a := v) (b := u)
      rw [Finset.card_univ]; omega
    obtain ⟨w, -, hw⟩ := exists_not_mem_of_card_lt hcard_gt2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨p⟩ := hdel u ⟨v, hvu.ne⟩ ⟨w, hw.2⟩
    cases p with
    | nil => exact hw.1 rfl
    | @cons _ mid _ hadj _ => exact mid.2 (hu_uniq mid.1 hadj)

/-- **Resolution of MathOverflow 313558** (Imrich, Kalinowski, and Pilsniak, Lviv Scottish Book,
Volume 1, page 21, 2018; posted on MathOverflow by Lviv Scottish Book, 2018). Every finite
biconnected simple graph `G` admits a distinguishing edge-colouring with `1 + ceil(Delta^{1/delta})`
colours. -/
theorem mathoverflow_313558 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBiconnected G →
        ∃ c : Sym2 V → Fin (1 + ⌈(G.maxDegree : ℝ) ^ ((1 : ℝ) / G.minDegree)⌉₊),
          IsDistinguishing G c := by
  intro V _ G _ hbi
  exact connected_distinguishing_le_one_add_ceil_rpow V G hbi.2.1 (biconnected_two_le_minDegree hbi)

/-- **Sharp Exponential Three-Colour Theorem.** Every finite simple connected graph `G` with
minimum degree `delta >= 2` and maximum degree `Delta <= 2 ^ delta` admits a distinguishing
edge-colouring with `3` colours (exponentially extending the linear regime `Delta <= 2 * delta`
of Grech and Kisielewicz, 2022, up to the sharp threshold `K_{delta, 2^delta}`). -/
theorem exponential_gap_distinguishing_le_three (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hmin : 2 ≤ G.minDegree) (hmax : G.maxDegree ≤ 2 ^ G.minDegree) :
    ∃ c : Sym2 V → Fin 3, IsDistinguishing G c := by
  obtain ⟨c, -, hc, -⟩ :=
    exists_distinguishing_of_maxDegree_le_pow V G 2 hconn hmin (le_refl 2) hmax
  exact ⟨c, hc⟩

/-- **Finite Regular Three-Colour Theorem** (recovering the finite case of Lehner, Pilsniak, and
Stawiski, 2020, 2022). Every finite simple connected `d`-regular graph with `d >= 2` admits a
distinguishing edge-colouring with `3` colours. -/
theorem regular_distinguishing_le_three (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    ∃ c : Sym2 V → Fin 3, IsDistinguishing G c := by
  have : Nonempty V := hconn.nonempty
  have hmin : G.minDegree = d := hreg.minDegree_eq
  have hmax : G.maxDegree = d := hreg.maxDegree_eq
  refine exponential_gap_distinguishing_le_three V G hconn (by omega) ?_
  rw [hmin, hmax]
  exact le_of_lt (Nat.lt_two_pow_self)

/-- **Finite Pendant-Free Square-Root Theorem** (recovering the finite case of Imrich,
Kalinowski, Pilsniak, and Wozniak, 2020, Theorem 1.5). Every finite simple connected graph `G`
with `2 <= G.minDegree` admits a distinguishing edge-colouring with `1 + ceil(sqrt(Delta))`
colours. -/
theorem pendantFree_distinguishing_le_one_add_ceil_sqrt (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hmin : 2 ≤ G.minDegree) :
    ∃ c : Sym2 V → Fin (1 + ⌈Real.sqrt (G.maxDegree : ℝ)⌉₊), IsDistinguishing G c := by
  let m : ℕ := ⌈Real.sqrt (G.maxDegree : ℝ)⌉₊
  have hΔ : 2 ≤ G.maxDegree := le_trans hmin (SimpleGraph.minDegree_le_maxDegree G)
  have hsq_eq : Real.sqrt (G.maxDegree : ℝ) = (G.maxDegree : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) :=
    Real.sqrt_eq_rpow (G.maxDegree : ℝ)
  obtain ⟨hm, hle2⟩ := two_le_ceil_rpow_and_le_pow (le_refl 2) hΔ
  have hm2 : 2 ≤ m := by change 2 ≤ ⌈Real.sqrt (G.maxDegree : ℝ)⌉₊; rw [hsq_eq]; exact hm
  have hmax : G.maxDegree ≤ m ^ G.minDegree := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) hmin)
    change G.maxDegree ≤ ⌈Real.sqrt (G.maxDegree : ℝ)⌉₊ ^ 2
    rw [hsq_eq]; exact hle2
  obtain ⟨c, -, hc, -⟩ := exists_distinguishing_of_maxDegree_le_pow V G m hconn hmin hm2 hmax
  let cast : Fin (m + 1) ≃ Fin (1 + m) := finCongr (Nat.add_comm m 1)
  exact ⟨fun e => cast (c e), fun φ hφ => hc φ fun e he => cast.injective (hφ e he)⟩

private theorem pow_gt_add_of_pow_lt {d m k : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hk : m ^ k < d) :
    d + k < m ^ d ∧ (m - 1) ^ d + k < m ^ d := by
  have hk_lt_pow : ∀ n : ℕ, n < m ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have h1 : 1 ≤ m ^ n := Nat.one_le_pow n m (by omega)
      have h2m : 2 * m ^ n ≤ m ^ (n + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hm
      omega
  have hk_lt_d : k < d := lt_trans (hk_lt_pow k) hk
  have hgap : ∀ n : ℕ, 2 ≤ n → (m - 1) ^ n + n < m ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ihn =>
      by_cases hn1 : n = 1
      · subst hn1
        let t := m - 1
        have hsub : m = t + 1 := by omega
        have ht1 : 1 ≤ t := by omega
        have hexp : m ^ 2 = t ^ 2 + 2 * t + 1 := by
          rw [hsub]; ring
        change t ^ 2 + 2 < m ^ 2
        omega
      · have step_ih := ihn (by omega)
        have h1 : 1 ≤ (m - 1) ^ n := Nat.one_le_pow n (m - 1) (by omega)
        have h2 : (m - 1) ^ (n + 1) + (m - 1) ^ n = m * (m - 1) ^ n := by
          have hsub : (m - 1) + 1 = m := by omega
          rw [pow_succ', ← add_one_mul, hsub]
        have h3 : m * ((m - 1) ^ n + n) < m ^ (n + 1) := by
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_left step_ih (by omega)
        have h4 : 2 * n ≤ m * n := Nat.mul_le_mul_right n hm
        have hdist : m * ((m - 1) ^ n + n) = m * (m - 1) ^ n + m * n := Nat.mul_add _ _ _
        omega
  have hsecond := hgap d hd
  have h1 : 1 ≤ (m - 1) ^ d := Nat.one_le_pow d (m - 1) (by omega)
  have hfirst : d + k < m ^ d := by
    by_cases hk0 : k = 0
    · omega
    · have hd3 : 3 ≤ d := by
        have : 2 ≤ m ^ k :=
          calc 2 = 2 ^ 1 := rfl
            _ ≤ m ^ 1 := Nat.pow_le_pow_left hm 1
            _ ≤ m ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h2d : 2 * d ≤ m ^ d := by
        have hind : ∀ n : ℕ, 3 ≤ n → 2 * n ≤ m ^ n := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ihn' =>
            by_cases hn2 : n = 2
            · subst hn2
              exact le_trans (by omega : 2 * (2 + 1) ≤ 8) (Nat.pow_le_pow_left hm 3)
            · have hi := ihn' (by omega)
              calc 2 * (n + 1) ≤ 2 * (2 * n) := by omega
                _ ≤ m * m ^ n := Nat.mul_le_mul hm hi
                _ = m ^ (n + 1) := (pow_succ' m n).symm
        exact hind d hd3
      omega
  exact ⟨hfirst, by omega⟩

private theorem completeBipartite_degree_inl (d q : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin d) (Fin q)).Adj] (i : Fin d) :
    (completeBipartiteGraph (Fin d) (Fin q)).degree (Sum.inl i) = q := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (completeBipartiteGraph (Fin d) (Fin q)).neighborFinset (Sum.inl i) =
      (Finset.univ : Finset (Fin q)).map Function.Embedding.inr := by
    ext x
    cases x with
    | inl i' =>
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.inr_apply, true_and,
        reduceCtorEq, exists_false, iff_false]
      intro h; rcases (SimpleGraph.mem_neighborFinset _ _ _).mp h with ⟨_, hr⟩ | ⟨hr, _⟩ <;>
        cases hr
    | inr j =>
      exact ⟨fun _ => Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩,
        fun _ => (SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem completeBipartite_degree_inr (d q : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin d) (Fin q)).Adj] (j : Fin q) :
    (completeBipartiteGraph (Fin d) (Fin q)).degree (Sum.inr j) = d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (completeBipartiteGraph (Fin d) (Fin q)).neighborFinset (Sum.inr j) =
      (Finset.univ : Finset (Fin d)).map Function.Embedding.inl := by
    ext x
    cases x with
    | inl i =>
      exact ⟨fun _ => Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩,
        fun _ => (SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
    | inr j' =>
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.inl_apply, true_and,
        reduceCtorEq, exists_false, iff_false]
      intro h; rcases (SimpleGraph.mem_neighborFinset _ _ _).mp h with ⟨hr, _⟩ | ⟨_, hr⟩ <;>
        cases hr
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Complete-Bipartite Sharpness Window Theorem.** For all integers `d >= 2`, `m >= 2`, `k >= 0`,
and `q` with `m ^ k < d` and `m ^ d - k <= q <= m ^ d` (including `q = m ^ d` for all `d, m >= 2` at
`k = 0`, as well as the non-`m ^ d` sub-power graphs for `1 <= k` with `m ^ k < d` noted by
Lehner, Pilsniak, and Stawiski, 2020, via Fisher and Isaak, 2008, and Imrich, Jerebic, and
Klavzar, 2008), the complete bipartite graph `K_{d, q}` is biconnected, has `minDegree = d`,
`maxDegree = q`, and `1 + ceil(Delta^(1/delta)) = m + 1`, admits a distinguishing
`(m + 1)`-edge-colouring,
and admits no distinguishing `m`-edge-colouring. -/
theorem completeBipartite_sharp_window (d m k q : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin d) (Fin q)).Adj]
    (hd : 2 ≤ d) (hm : 2 ≤ m) (hk : m ^ k < d) (hq_lo : m ^ d - k ≤ q) (hq_hi : q ≤ m ^ d) :
    IsBiconnected (completeBipartiteGraph (Fin d) (Fin q)) ∧
      (completeBipartiteGraph (Fin d) (Fin q)).minDegree = d ∧
      (completeBipartiteGraph (Fin d) (Fin q)).maxDegree = q ∧
      1 + ⌈((completeBipartiteGraph (Fin d) (Fin q)).maxDegree : ℝ) ^
        ((1 : ℝ) / (completeBipartiteGraph (Fin d) (Fin q)).minDegree)⌉₊ = m + 1 ∧
      (∃ c : Sym2 (Fin d ⊕ Fin q) → Fin (m + 1),
        IsDistinguishing (completeBipartiteGraph (Fin d) (Fin q)) c) ∧
      (∀ c : Sym2 (Fin d ⊕ Fin q) → Fin m,
        ¬IsDistinguishing (completeBipartiteGraph (Fin d) (Fin q)) c) := by
  let G : SimpleGraph (Fin d ⊕ Fin q) := completeBipartiteGraph (Fin d) (Fin q)
  obtain ⟨hdk_lt, hm1_lt⟩ := pow_gt_add_of_pow_lt hd hm hk
  have hd_lt_q : d < q := by omega
  have hq_ge3 : 3 ≤ q := by omega
  let i₀ : Fin d := ⟨0, by omega⟩
  let j₀ : Fin q := ⟨0, by omega⟩
  have : Nonempty (Fin d ⊕ Fin q) := ⟨Sum.inl i₀⟩
  have hconn : G.Connected := by
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hto : ∀ x : Fin d ⊕ Fin q, G.Reachable (Sum.inl i₀) x := fun x => by
      cases x with
      | inl i =>
        have h1 : G.Adj (Sum.inl i₀) (Sum.inr j₀) := Or.inl ⟨rfl, rfl⟩
        have h2 : G.Adj (Sum.inr j₀) (Sum.inl i) := Or.inr ⟨rfl, rfl⟩
        exact h1.reachable.trans h2.reachable
      | inr j => exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    exact (hto a).symm.trans (hto b)
  have hbi : IsBiconnected G := by
    refine ⟨by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega, hconn, fun v => ?_⟩
    obtain ⟨i_w, hi_w⟩ : ∃ i : Fin d, (Sum.inl i : Fin d ⊕ Fin q) ≠ v := by
      cases v with
      | inl iv =>
        obtain ⟨i', hi'⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) iv
        exact ⟨i', fun h => hi' (Sum.inl.inj h)⟩
      | inr _ => exact ⟨i₀, Sum.inl_ne_inr⟩
    obtain ⟨j_w, hj_w⟩ : ∃ j : Fin q, (Sum.inr j : Fin d ⊕ Fin q) ≠ v := by
      cases v with
      | inl _ => exact ⟨j₀, Sum.inr_ne_inl⟩
      | inr jv =>
        obtain ⟨j', hj'⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) jv
        exact ⟨j', fun h => hj' (Sum.inr.inj h)⟩
    let base : ({v}ᶜ : Set (Fin d ⊕ Fin q)) := ⟨Sum.inl i_w, hi_w⟩
    let hub : ({v}ᶜ : Set (Fin d ⊕ Fin q)) := ⟨Sum.inr j_w, hj_w⟩
    have hbh : (G.induce ({v}ᶜ : Set (Fin d ⊕ Fin q))).Adj base hub := Or.inl ⟨rfl, rfl⟩
    have : Nonempty ({v}ᶜ : Set (Fin d ⊕ Fin q)) := ⟨base⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hto : ∀ x : ({v}ᶜ : Set (Fin d ⊕ Fin q)),
        (G.induce ({v}ᶜ : Set (Fin d ⊕ Fin q))).Reachable base x := by
      rintro ⟨x, hx⟩
      cases x with
      | inl i =>
        have h2 : (G.induce ({v}ᶜ : Set (Fin d ⊕ Fin q))).Adj hub ⟨Sum.inl i, hx⟩ :=
          Or.inr ⟨rfl, rfl⟩
        exact hbh.reachable.trans h2.reachable
      | inr j =>
        exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    exact (hto a).symm.trans (hto b)
  have hmin : G.minDegree = d := by
    apply le_antisymm
    · have := G.minDegree_le_degree (Sum.inr j₀)
      rw [completeBipartite_degree_inr] at this
      exact this
    · refine G.le_minDegree_of_forall_le_degree d fun x => ?_
      cases x with
      | inl i => rw [completeBipartite_degree_inl]; omega
      | inr j => rw [completeBipartite_degree_inr]
  have hmax : G.maxDegree = q := by
    apply le_antisymm
    · refine G.maxDegree_le_of_forall_degree_le q fun x => ?_
      cases x with
      | inl i => rw [completeBipartite_degree_inl]
      | inr j => rw [completeBipartite_degree_inr]; omega
    · have := G.degree_le_maxDegree (Sum.inl i₀)
      rw [completeBipartite_degree_inl] at this
      exact this
  have hceil : ⌈(q : ℝ) ^ ((1 : ℝ) / (d : ℝ))⌉₊ = m := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_pos : (0 : ℝ) < (1 : ℝ) / (d : ℝ) := div_pos one_pos hd_pos
    have hpow_inv : ∀ x : ℝ, 0 ≤ x → (x ^ d) ^ ((1 : ℝ) / (d : ℝ)) = x := fun x hx => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel (ne_of_gt hd_pos),
        Real.rpow_one]
    apply le_antisymm
    · refine Nat.ceil_le.mpr ?_
      have hq_le : (q : ℝ) ≤ (m : ℝ) ^ d := by exact_mod_cast hq_hi
      calc (q : ℝ) ^ ((1 : ℝ) / (d : ℝ))
          ≤ ((m : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le (le_of_lt hinv_pos)
        _ = (m : ℝ) := hpow_inv (m : ℝ) (Nat.cast_nonneg m)
    · have hm1_lt_q : ((m - 1 : ℕ) : ℝ) ^ d < (q : ℝ) := by
        exact_mod_cast (by omega : (m - 1) ^ d < q)
      have hlt_rpow : ((m - 1 : ℕ) : ℝ) < (q : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
        calc ((m - 1 : ℕ) : ℝ)
            = (((m - 1 : ℕ) : ℝ) ^ d) ^ ((1 : ℝ) / (d : ℝ)) :=
              (hpow_inv _ (Nat.cast_nonneg _)).symm
          _ < (q : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
              Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg _) d) hm1_lt_q hinv_pos
      have hlt_nat : m - 1 < ⌈(q : ℝ) ^ ((1 : ℝ) / (d : ℝ))⌉₊ :=
        Nat.lt_ceil.mpr hlt_rpow
      omega
  have hbound_eq : 1 + ⌈(G.maxDegree : ℝ) ^ ((1 : ℝ) / (G.minDegree : ℝ))⌉₊ = m + 1 := by
    rw [hmax, hmin, hceil, Nat.add_comm]
  have hupper : ∃ c : Sym2 (Fin d ⊕ Fin q) → Fin (m + 1), IsDistinguishing G c := by
    obtain ⟨c, -, hc, -⟩ := exists_distinguishing_of_maxDegree_le_pow (Fin d ⊕ Fin q) G m hconn
      (by rw [hmin]; exact hd) hm (by rw [hmax, hmin]; exact hq_hi)
    exact ⟨c, hc⟩
  have hlower : ∀ c : Sym2 (Fin d ⊕ Fin q) → Fin m, ¬IsDistinguishing G c := by
    intro c hdist
    let sig : Fin q → (Fin d → Fin m) := fun j i => c s(Sum.inl i, Sum.inr j)
    let mkAut : Equiv.Perm (Fin d) → Equiv.Perm (Fin q) → (G ≃g G) := fun σ τ =>
      { toEquiv := Equiv.sumCongr σ τ
        map_rel_iff' := by
          intro a b
          cases a <;> cases b <;> simp [G, completeBipartiteGraph] }
    have hpres_of : ∀ (σ : Equiv.Perm (Fin d)) (τ : Equiv.Perm (Fin q)),
        (∀ (i : Fin d) (j : Fin q), sig (τ j) (σ i) = sig j i) →
        ∀ e ∈ G.edgeSet, c (e.map (mkAut σ τ)) = c e := by
      intro σ τ hστ e he
      induction e using Sym2.ind with
      | _ a b =>
        change G.Adj a b at he
        cases a with
        | inl i =>
          cases b with
          | inl _ => simp [G, completeBipartiteGraph] at he
          | inr j =>
            rw [Sym2.map_mk]
            exact hστ i j
        | inr j =>
          cases b with
          | inl i =>
            rw [Sym2.map_mk, Sym2.eq_swap, @Sym2.eq_swap _ (Sum.inr j) (Sum.inl i)]
            exact hστ i j
          | inr _ => simp [G, completeBipartiteGraph] at he
    by_cases hinj : Function.Injective sig
    · let S : Finset (Fin d → Fin m) := Finset.univ.image sig
      have hScard : S.card = q := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let Tc : Finset (Fin d → Fin m) := Sᶜ
      have hTcard : Tc.card ≤ k := by
        rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hScard]
        omega
      let prof : Fin d → (Tc → Fin m) := fun i t => t.1 i
      have hcard_lt : Fintype.card (Tc → Fin m) < Fintype.card (Fin d) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
        exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hTcard) hk
      obtain ⟨i₁, i₂, hi12, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt prof hcard_lt
      let σ : Equiv.Perm (Fin d) := Equiv.swap i₁ i₂
      have hσ_fix_Tc : ∀ t ∈ Tc, (fun i => t (σ i)) = t := by
        intro t ht
        have h12 : t i₁ = t i₂ := congrFun hpeq ⟨t, ht⟩
        funext i
        by_cases h1 : i = i₁
        · subst h1; simp only [σ, Equiv.swap_apply_left]; exact h12.symm
        · by_cases h2 : i = i₂
          · subst h2; simp only [σ, Equiv.swap_apply_right]; exact h12
          · simp only [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hσ_mem_S : ∀ j : Fin q, (fun i => sig j (σ i)) ∈ S := by
        intro j
        by_contra hnot
        have ht : (fun i => sig j (σ i)) ∈ Tc := Finset.mem_compl.mpr hnot
        have hfix := hσ_fix_Tc _ ht
        have hback : (fun i => sig j (σ (σ i))) = sig j := by
          funext i; simp only [σ, Equiv.swap_apply_self]
        rw [hback] at hfix
        exact hnot (hfix ▸ Finset.mem_image_of_mem sig (Finset.mem_univ j))
      have hτ_ex : ∀ j : Fin q, ∃ j' : Fin q, sig j' = fun i => sig j (σ i) := by
        intro j
        obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp (hσ_mem_S j)
        exact ⟨j', hj'⟩
      let τfn : Fin q → Fin q := fun j => Classical.choose (hτ_ex j)
      have hτ_spec : ∀ j : Fin q, sig (τfn j) = fun i => sig j (σ i) :=
        fun j => Classical.choose_spec (hτ_ex j)
      have hτ_inv : Function.LeftInverse τfn τfn := by
        intro j
        refine hinj ?_
        rw [hτ_spec (τfn j), hτ_spec j]
        funext i; simp only [σ, Equiv.swap_apply_self]
      let τ : Equiv.Perm (Fin q) := ⟨τfn, τfn, hτ_inv, hτ_inv⟩
      have hφ1 := hdist (mkAut σ τ) (hpres_of σ τ fun i j => by
        have h := congrFun (hτ_spec j) (σ i)
        simp only [τ, Equiv.coe_fn_mk, σ, Equiv.swap_apply_self] at h ⊢
        exact h)
      have happ : (Sum.inl (σ i₁) : Fin d ⊕ Fin q) = Sum.inl i₁ :=
        congrArg (fun ψ : G ≃g G => ψ (Sum.inl i₁)) hφ1
      have happ' : i₂ = i₁ := by
        simpa only [σ, Equiv.swap_apply_left, Sum.inl.injEq] using happ
      exact hi12 happ'.symm
    · have hex : ∃ j₁ j₂ : Fin q, j₁ ≠ j₂ ∧ sig j₁ = sig j₂ := by
        by_contra hno
        exact hinj fun j₁ j₂ h => by
          by_contra hne
          exact hno ⟨j₁, j₂, hne, h⟩
      obtain ⟨j₁, j₂, hj12, hseq⟩ := hex
      let τ : Equiv.Perm (Fin q) := Equiv.swap j₁ j₂
      have hφ1 := hdist (mkAut (Equiv.refl _) τ) (hpres_of (Equiv.refl _) τ fun i j => by
        simp only [Equiv.refl_apply]
        by_cases h1 : j = j₁
        · subst h1; simp only [τ, Equiv.swap_apply_left, hseq]
        · by_cases h2 : j = j₂
          · subst h2; simp only [τ, Equiv.swap_apply_right, hseq]
          · simp only [τ, Equiv.swap_apply_of_ne_of_ne h1 h2])
      have happ : (Sum.inr (τ j₁) : Fin d ⊕ Fin q) = Sum.inr j₁ :=
        congrArg (fun ψ : G ≃g G => ψ (Sum.inr j₁)) hφ1
      have happ' : j₂ = j₁ := by
        simpa only [τ, Equiv.swap_apply_left, Sum.inr.injEq] using happ
      exact hj12 happ'.symm
  exact ⟨hbi, hmin, hmax, hbound_eq, hupper, hlower⟩

end Mathoverflow313558

end
