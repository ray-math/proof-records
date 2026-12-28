import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange448Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange448Table : List Erdos1011PriceWitness := [
  ⟨448, 64, 8, 8, 24⟩,
  ⟨448, 128, 8, 8, 24⟩,
  ⟨448, 192, 8, 10, 36⟩,
  ⟨448, 256, 8, 8, 24⟩,
  ⟨448, 320, 8, 10, 36⟩,
  ⟨448, 384, 8, 10, 36⟩,
  ⟨448, 448, 0, 12, 36⟩,
  ⟨449, 1, 8, 6, 30⟩,
  ⟨449, 64, 8, 8, 32⟩,
  ⟨449, 65, 8, 8, 48⟩,
  ⟨449, 128, 8, 8, 32⟩,
  ⟨449, 129, 8, 8, 48⟩,
  ⟨449, 192, 6, 10, 50⟩,
  ⟨449, 193, 6, 10, 54⟩,
  ⟨449, 256, 8, 8, 32⟩,
  ⟨449, 257, 8, 8, 48⟩,
  ⟨449, 320, 6, 10, 50⟩,
  ⟨449, 321, 6, 10, 54⟩,
  ⟨449, 384, 6, 10, 50⟩,
  ⟨449, 385, 6, 10, 54⟩,
  ⟨449, 448, 4, 10, 52⟩,
  ⟨449, 449, 0, 12, 48⟩,
  ⟨450, 2, 8, 6, 30⟩,
  ⟨450, 64, 8, 8, 32⟩,
  ⟨450, 66, 8, 8, 48⟩,
  ⟨450, 128, 8, 8, 32⟩,
  ⟨450, 130, 8, 8, 48⟩,
  ⟨450, 192, 6, 10, 50⟩,
  ⟨450, 194, 6, 10, 54⟩,
  ⟨450, 256, 8, 8, 32⟩,
  ⟨450, 258, 8, 8, 48⟩,
  ⟨450, 320, 6, 10, 50⟩,
  ⟨450, 322, 6, 10, 54⟩,
  ⟨450, 384, 6, 10, 50⟩,
  ⟨450, 386, 6, 10, 54⟩,
  ⟨450, 448, 4, 10, 52⟩,
  ⟨450, 450, 0, 12, 48⟩,
  ⟨451, 1, 6, 6, 36⟩,
  ⟨451, 2, 6, 6, 36⟩,
  ⟨451, 64, 6, 6, 36⟩,
  ⟨451, 65, 6, 8, 56⟩,
  ⟨451, 66, 6, 8, 56⟩,
  ⟨451, 128, 6, 6, 36⟩,
  ⟨451, 129, 6, 8, 56⟩,
  ⟨451, 130, 6, 8, 56⟩,
  ⟨451, 192, 6, 8, 56⟩,
  ⟨451, 193, 6, 8, 68⟩,
  ⟨451, 194, 6, 8, 68⟩,
  ⟨451, 256, 6, 6, 36⟩,
  ⟨451, 257, 6, 8, 56⟩,
  ⟨451, 258, 6, 8, 56⟩,
  ⟨451, 320, 6, 8, 56⟩,
  ⟨451, 321, 6, 8, 68⟩,
  ⟨451, 322, 6, 8, 68⟩,
  ⟨451, 384, 6, 8, 56⟩,
  ⟨451, 385, 6, 8, 68⟩,
  ⟨451, 386, 6, 8, 68⟩,
  ⟨451, 448, 4, 10, 64⟩,
  ⟨451, 449, 4, 10, 66⟩,
  ⟨451, 450, 4, 10, 66⟩,
  ⟨452, 4, 8, 6, 30⟩,
  ⟨452, 64, 8, 8, 32⟩,
  ⟨452, 68, 8, 8, 48⟩,
  ⟨452, 128, 8, 8, 32⟩,
  ⟨452, 132, 8, 8, 48⟩,
  ⟨452, 192, 6, 10, 50⟩,
  ⟨452, 196, 6, 10, 54⟩,
  ⟨452, 256, 8, 8, 32⟩,
  ⟨452, 260, 8, 8, 48⟩,
  ⟨452, 320, 6, 10, 50⟩,
  ⟨452, 324, 6, 10, 54⟩,
  ⟨452, 384, 6, 10, 50⟩,
  ⟨452, 388, 6, 10, 54⟩,
  ⟨452, 448, 4, 10, 52⟩,
  ⟨452, 452, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange448Keys : erdos1011PriceS9A6L5EdgeRange448Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange448Domain 448 5 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange448Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange448Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange448 {R J : Nat}
    (hR : 448 ≤ R ∧ R < 453) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange448Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange448Keys erdos1011PriceS9A6L5EdgeRange448Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange448
