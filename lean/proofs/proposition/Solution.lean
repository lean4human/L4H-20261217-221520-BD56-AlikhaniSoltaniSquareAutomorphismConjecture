-- trureturing-ref: 6e7df66903a10d1e0fc2abe4988c678c4aff1795
import Target
import D5.S3.Combinatorics.Graph.Distances.AlikhaniSoltaniSquareAutomorphismRefutation

private theorem frozenSquare_eq {V : Type} (G : SimpleGraph V) :
    alikhaniSoltaniSquare G = AlikhaniSoltaniSquareAutomorphismRefutation.square G :=
  rfl

private theorem frozenAutomorphisms_eq {V : Type} (G : SimpleGraph V) :
    alikhaniSoltaniAutomorphisms G =
      AlikhaniSoltaniSquareAutomorphismRefutation.automorphisms G :=
  rfl

private theorem frozenClaim_eq :
    wishpool_target_prop = AlikhaniSoltaniSquareAutomorphismRefutation.claim := by
  simp only [wishpool_target_prop, alikhaniSoltaniClauseI, alikhaniSoltaniClauseII,
    frozenSquare_eq, frozenAutomorphisms_eq]
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rw [frozenClaim_eq]
  exact AlikhaniSoltaniSquareAutomorphismRefutation.result
