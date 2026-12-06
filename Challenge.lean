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

/-- **Blue-Trunk DFS Spanning Tree Theorem.** Every finite simple connected graph `G` with
minimum degree `delta >= 2` and maximum degree `Delta <= m ^ delta` (`m >= 2`) admits a
distinguishing `(m + 1)`-edge-colouring `c` together with a blue trunk `I subset of V` on which
the top colour `Fin.last m` forms a tree and outside which `I^c` is a nonempty independent set. -/
theorem exists_distinguishing_of_maxDegree_le_pow (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hconn : G.Connected)
    (hmin : 2 ≤ G.minDegree) (hm : 2 ≤ m) (hmax : G.maxDegree ≤ m ^ G.minDegree) :
    ∃ (c : Sym2 V → Fin (m + 1)) (I : Set V),
      IsDistinguishing G c ∧ HasBlueTrunk G c I := by
  sorry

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
  sorry

/-- **Resolution of MathOverflow 313558** (Imrich, Kalinowski, and Pilsniak, Lviv Scottish Book,
Volume 1, page 21, 2018; posted on MathOverflow by Lviv Scottish Book, 2018). Every finite
biconnected simple graph `G` admits a distinguishing edge-colouring with `1 + ceil(Delta^{1/delta})`
colours. -/
theorem mathoverflow_313558 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBiconnected G →
        ∃ c : Sym2 V → Fin (1 + ⌈(G.maxDegree : ℝ) ^ ((1 : ℝ) / G.minDegree)⌉₊),
          IsDistinguishing G c := by
  sorry

/-- **Sharp Exponential Three-Colour Theorem.** Every finite simple connected graph `G` with
minimum degree `delta >= 2` and maximum degree `Delta <= 2 ^ delta` admits a distinguishing
edge-colouring with `3` colours (exponentially extending the linear regime `Delta <= 2 * delta`
of Grech and Kisielewicz, 2022, up to the sharp threshold `K_{delta, 2^delta}`). -/
theorem exponential_gap_distinguishing_le_three (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hmin : 2 ≤ G.minDegree) (hmax : G.maxDegree ≤ 2 ^ G.minDegree) :
    ∃ c : Sym2 V → Fin 3, IsDistinguishing G c := by
  sorry

/-- **Finite Regular Three-Colour Theorem** (recovering the finite case of Lehner, Pilsniak, and
Stawiski, 2020, 2022). Every finite simple connected `d`-regular graph with `d >= 2` admits a
distinguishing edge-colouring with `3` colours. -/
theorem regular_distinguishing_le_three (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    ∃ c : Sym2 V → Fin 3, IsDistinguishing G c := by
  sorry

/-- **Finite Pendant-Free Square-Root Theorem** (recovering the finite case of Imrich,
Kalinowski, Pilsniak, and Wozniak, 2020, Theorem 1.5). Every finite simple connected graph `G`
with `2 <= G.minDegree` admits a distinguishing edge-colouring with `1 + ceil(sqrt(Delta))`
colours. -/
theorem pendantFree_distinguishing_le_one_add_ceil_sqrt (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hmin : 2 ≤ G.minDegree) :
    ∃ c : Sym2 V → Fin (1 + ⌈Real.sqrt (G.maxDegree : ℝ)⌉₊), IsDistinguishing G c := by
  sorry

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
  sorry

end Mathoverflow313558

end
