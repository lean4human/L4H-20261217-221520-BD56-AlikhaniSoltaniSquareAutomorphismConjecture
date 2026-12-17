import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Diam

open SimpleGraph
open scoped ENat

/-- The graph square on the original vertex type. -/
def alikhaniSoltaniSquare {V : Type} (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ 2
  symm := ⟨fun u v h => ⟨h.1.symm, by simpa only [edist_comm (u := v) (v := u)] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Graph automorphisms viewed as permutations of the common vertex type. -/
def alikhaniSoltaniAutomorphisms {V : Type} (G : SimpleGraph V) : Set (Equiv.Perm V) :=
  Set.range (fun f : G ≃g G => f.toEquiv)

/-- Conjecture 2.17(i). -/
def alikhaniSoltaniClauseI : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    G.radius < G.ediam → G.ediam ≤ 2 * G.radius - 2 →
    alikhaniSoltaniAutomorphisms G = alikhaniSoltaniAutomorphisms (alikhaniSoltaniSquare G)

/-- Conjecture 2.17(ii). -/
def alikhaniSoltaniClauseII : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    G.IsBipartite → 2 < G.radius →
    alikhaniSoltaniAutomorphisms G = alikhaniSoltaniAutomorphisms (alikhaniSoltaniSquare G)

/-- Both claims of Alikhani and Soltani's Conjecture 2.17. -/
def wishpool_target_prop : Prop :=
  alikhaniSoltaniClauseI ∧
    alikhaniSoltaniClauseII
